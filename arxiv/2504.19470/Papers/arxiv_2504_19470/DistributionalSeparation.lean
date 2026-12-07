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

public import Papers.arxiv_2504_19470.DistDefs
public import Papers.arxiv_2504_19470.Hierarchy
public import Papers.arxiv_2504_19470.LLPYOracleItem1
public import Papers.arxiv_2504_19470.LLPYOracleItem2Main

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import Papers.arxiv_2504_19470.QMAToPQP

/-!
# Distributional Oracle Separation `QMA^D ⊄ polyQCPH^D` (Theorem 5.3)

This module proves **Theorem 5.3** of Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error
Complexity Classes* (`arXiv:2504.19470`): there exists a distributional oracle `D` such that
`QMA^D ⊄ polyQCPH^D` (for both decision languages and promise problems), by diagonalizing over all
countable `polyQCPH` verifier triples `(i, p, V)` using the `[LLPY24]` distributional oracle family
(`llpyDistOracle`) together with Lemma 5.2 (Items 1 and 2).

## Main results

* `Papers.arxiv_2504_19470.exists_distributionalOracle_QMA_not_subset_polyQCPH`: **Theorem 5.3**
  (decision-language and promise-problem separation `∃ D, QMA^D ⊄ polyQCPH^D`).
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Finset LLPY
open scoped BigOperators

/-! ### 1. Input-Bit Independence and Oracle Locality of `llpyQMAVerifier` -/

/-- `llpyQMAVerifier` never reads qubits `[0, n)` except via the final `swapCodes outPos`, so its
acceptance probability depends ONLY on `x.length` (not on the individual bits of `x`). -/
theorem llpyQMAVerifier_acceptProb_eq_of_length_eq (U : QuantumOracle) {x₁ x₂ : List Bool}
    (hlen : x₁.length = x₂.length) (ψ : Qubits (llpyQMAVerifier.witnessLength x₁.length)) :
    llpyQMAVerifier.acceptProb U x₁ ψ =
      llpyQMAVerifier.acceptProb U x₂ (hlen ▸ ψ) := by
  let n := x₁.length
  let W := llpyVerifierWidth n
  let oP := llpyOutPos n
  let emb : Fin (llpyQMAVerifier.witnessLength n) ↪ Fin W := llpyQMAVerifier.witnessQubits n
  have hcast_lhs : llpyQMAVerifier.acceptProb U x₁ ψ =
      measureProb
        ((ofOracleCodes W U (llpyVerifierGates n)).eval (embedState emb (inputState W x₁) ψ))
        (accepting W) := rfl
  have hcast_rhs : llpyQMAVerifier.acceptProb U x₂ (hlen ▸ ψ) =
      measureProb
        ((ofOracleCodes W U (llpyVerifierGates n)).eval (embedState emb (inputState W x₂) ψ))
        (accepting W) := by
    simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq]
    generalize x₂.length = m at hlen ⊢
    cases hlen
    rfl
  have hoP_lt : oP < W := by unfold W llpyVerifierWidth llpyScrPos oP; omega
  have hW_pos : 0 < W := lt_of_le_of_lt (Nat.zero_le _) hoP_lt
  have hnoP : n ≤ oP := by
    unfold oP llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; omega
  -- Define the XOR mask `mask : Fin W → Bool` flipping bit `j < n` iff `x₁[j] ≠ x₂[j]`.
  let mask : Fin W → Bool := fun p =>
    if p.1 < n then x₁.getD p.1 false ^^ x₂.getD p.1 false else false
  let perm : (Fin W → Bool) ≃ (Fin W → Bool) :=
    { toFun := fun y p => y p ^^ mask p
      invFun := fun y p => y p ^^ mask p
      left_inv := fun y => by
        funext p; dsimp only; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      right_inv := fun y => by
        funext p; dsimp only; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] }
  let P_iso : Qubits W ≃ₗᵢ[ℂ] Qubits W :=
    { toFun := fun φ => WithLp.toLp 2 fun y => φ.ofLp (perm y)
      invFun := fun φ => WithLp.toLp 2 fun y => φ.ofLp (perm y)
      map_add' := fun _ _ => by ext y; rfl
      map_smul' := fun _ _ => by ext y; rfl
      left_inv := fun φ => by ext y; simp [perm]
      right_inv := fun φ => by ext y; simp [perm]
      norm_map' := fun φ => by
        change ‖WithLp.toLp 2 (fun y => φ.ofLp (perm y))‖ = ‖φ‖
        have hsq : ‖WithLp.toLp 2 (fun y => φ.ofLp (perm y))‖ ^ 2 = ‖φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp perm (fun y => ‖φ.ofLp y‖ ^ 2)
        have h1 := norm_nonneg (WithLp.toLp 2 (fun y => φ.ofLp (perm y)))
        have h2 := norm_nonneg φ
        nlinarith }
  have hP_ket (z : Fin W → Bool) : P_iso (ket z) = ket (perm z) := by
    ext y
    simp only [P_iso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, ket_apply]
    have hiff : perm y = z ↔ y = perm z := by
      constructor <;> intro h
      · rw [← h]; exact (perm.left_inv y).symm
      · rw [h]; exact perm.left_inv z
    rw [if_congr hiff rfl rfl]
  -- `P_iso` maps `embedState emb (inputState W x₁) ψ` to `x₂`!
  have hP_init : P_iso (embedState emb (inputState W x₁) ψ) =
      embedState emb (inputState W x₂) ψ := by
    rw [embedState_eq_sum, embedState_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, hP_ket]
    refine congrArg (fun z => ψ.ofLp e • ket z) ?_
    funext p
    dsimp only [perm, Equiv.coe_fn_mk, mask]
    by_cases hp : p.1 < n
    · rw [ite_eq_left hp]
      have hnot : ∀ i : Fin (llpyQMAVerifier.witnessLength n), emb i ≠ p := fun i hi => by
        have hval : i.1 + n = p.1 := congrArg Fin.val hi
        omega
      rw [glue_of_not _ _ _ hnot, glue_of_not _ _ _ hnot]
      simp only [inputState]
      cases x₁.getD p.1 false <;> cases x₂.getD p.1 false <;> decide
    · rw [ite_eq_right hp, Bool.xor_false]
      by_cases hex : ∃ i, emb i = p
      · obtain ⟨i, rfl⟩ := hex; rw [glue_apply_emb, glue_apply_emb]
      · push Not at hex
        rw [glue_of_not _ _ _ hex, glue_of_not _ _ _ hex]
        simp [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : x₁.length ≤ p.1),
          List.getElem?_eq_none (by omega : x₂.length ≤ p.1)]
  -- Every gate in `bodyGates` (all of `llpyVerifierGates n` EXCEPT the final `swapCodes oP`)
  -- never touches `[0, n)` at all, so `P_iso` commutes with `bodyGates`!
  let bodyGates : List UnitaryOracleGateCode :=
    llpyStep1LoadR n ++ llpyStep2Grover n ++ llpyStepHadE n ++ llpyStep4PrepDual n ++
      llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n ++
      embedClassicalCodes ((List.range (n + 1)).map fun k => (false, llpyHdrPos n + k, [])) ++
      oracleKickbackCodes oP
        ((List.range (n + 2)).map (fun k => llpyHdrPos n + k) ++
          (List.range (llpyWordBits n)).map fun k => llpyEPos n + k) ++
      embedClassicalCodes ((List.range (n + 1)).map fun k => (false, llpyHdrPos n + k, []))
  have hsplit_gates : llpyVerifierGates n = bodyGates ++ embedClassicalCodes (swapCodes oP) := by
    unfold bodyGates; simp only [llpyVerifierGates_eq, llpyStep8Check_eq,
      embedClassicalCodes_eq_map]
    simp [oP, List.map_append, List.append_assoc]
  have hbody_ge : ∀ g ∈ bodyGates, match g with
      | .gate (_, _, t, cs) => n ≤ t ∧ ∀ c ∈ cs, n ≤ c
      | .oracle _ ctrl qs => (∀ c, ctrl = some c → n ≤ c) ∧ ∀ q ∈ qs, n ≤ q := by
    have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
        llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
        llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
        llpyInPos n = llpyMinusQ n + 1 ∧
        llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) ∧
        oP = llpyCPos n + llpyWordBits n ∧ llpyScrPos n = oP + 1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro g hg
    simp only [bodyGates, List.mem_append] at hg
    rcases hg with ((((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
    · unfold llpyStep1LoadR at hg
      obtain ⟨j, _, hg⟩ := List.mem_flatMap.mp hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        obtain ⟨k, _, hc⟩ := List.mem_flatMap.mp hc
        split_ifs at hc
        · obtain rfl := List.mem_singleton.mp hc; exact ⟨by omega, by simp⟩
        · simp at hc
      · simp only [oracleKickbackCodes_eq] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact ⟨by omega, by simp⟩
        · exact ⟨fun c hc => by injection hc with h; omega, fun q hq => by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq; omega⟩
        · exact ⟨by omega, by simp⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        obtain ⟨k, _, hc⟩ := List.mem_flatMap.mp hc
        split_ifs at hc
        · obtain rfl := List.mem_singleton.mp hc; exact ⟨by omega, by simp⟩
        · simp at hc
    · unfold llpyStep2Grover at hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
      · obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by omega, by simp⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
            or_false] at hc
          rcases hc with ((((hc | (rfl | hc)) | rfl) | (rfl | hc)) | hc)
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp⟩
          · exact ⟨by omega, by simp⟩
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
          · exact ⟨by omega, by simp; omega⟩
          · exact ⟨by omega, by simp⟩
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp⟩
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by omega, by simp⟩
    · unfold llpyStep4PrepDual at hg
      split_ifs at hg
      · simp at hg
      · simp only [List.mem_append] at hg
        rcases hg with hg | hg
        · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by omega, by simp⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
          obtain ⟨col, _, hc⟩ := List.mem_flatMap.mp hc
          split_ifs at hc
          · obtain rfl := List.mem_singleton.mp hc; exact ⟨by omega, by simp; omega⟩
          · simp at hc
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      simp only [List.mem_append] at hc
      rcases hc with (((hc | hc) | hc) | hc) | hc
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp⟩
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
      · simp only [bitVecGadgetCodes_eq] at hc
        simp only [List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
        · obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
          simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hc
          rcases hc with (((rfl | hc) | rfl) | hc) | rfl
          · exact ⟨by omega, by simp⟩
          · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
            refine ⟨by simp; omega, fun q hq => ?_⟩
            obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq; omega
          · exact ⟨by omega, by simp; omega⟩
          · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
            refine ⟨by simp; omega, fun q hq => ?_⟩
            obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq; omega
          · exact ⟨by omega, by simp⟩
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp; omega⟩
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by omega, by simp⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp⟩
    · simp only [oracleKickbackCodes_eq] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨by omega, by simp⟩
      · refine ⟨fun c hc => by injection hc with h; omega, fun q hq => ?_⟩
        simp only [List.mem_append, List.mem_map] at hq
        rcases hq with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> omega
      · exact ⟨by omega, by simp⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨by omega, by simp⟩
  -- Any placed gate whose wires are all `≥ n` commutes with `P_iso`!
  have hplaced_comm (pg : PlacedGate W) (hpg : ∀ i, n ≤ (pg.wires i).1) (φ : Qubits W) :
      pg.eval (P_iso φ) = P_iso (pg.eval φ) := by
    have hcomp (u : Fin W → Bool) : perm u ∘ pg.wires = u ∘ pg.wires := by
      funext i; dsimp only [perm, Equiv.coe_fn_mk, mask, Function.comp_apply]
      rw [ite_eq_right (by have := hpg i; omega), Bool.xor_false]
    have hmat_eq (y z : Fin W → Bool) :
        (pg.matrix : Matrix _ _ ℂ) (perm y) (perm z) = (pg.matrix : Matrix _ _ ℂ) y z := by
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hag_iff : (∀ j, (¬∃ i, pg.wires i = j) → perm y j = perm z j) ↔
          (∀ j, (¬∃ i, pg.wires i = j) → y j = z j) := by
        constructor <;> intro h j hj
        · have h1 := h j hj
          dsimp only [perm, Equiv.coe_fn_mk] at h1
          have h2 := congrArg (· ^^ mask j) h1
          simpa [Bool.xor_assoc] using h2
        · dsimp only [perm, Equiv.coe_fn_mk]; rw [h j hj]
      by_cases hag : ∀ j, (¬∃ i, pg.wires i = j) → y j = z j
      · rw [ite_eq_left (hag_iff.mpr hag), ite_eq_left hag, hcomp, hcomp]
      · rw [ite_eq_right (mt hag_iff.mp hag), ite_eq_right hag]
    ext y
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, P_iso,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp]
    conv_rhs => rw [← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hmat_eq y z]
  have hctrl_comm {k : ℕ} (inv : Bool) (e : Fin k ↪ Fin W) (he : ∀ i, n ≤ (e i).1)
      (φ : Qubits W) :
      (PlacedGate.ctrlPhase inv e).eval (P_iso φ) =
        P_iso ((PlacedGate.ctrlPhase inv e).eval φ) := by
    ext y
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, P_iso,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp]
    conv_rhs => rw [← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [PlacedGate.ctrlPhase_matrix_apply, PlacedGate.ctrlPhase_matrix_apply]
    have hperm_eq : perm y = perm z ↔ y = z := perm.injective.eq_iff
    have hbit (i : Fin k) : perm z (e i) = z (e i) := by
      dsimp only [perm, Equiv.coe_fn_mk, mask]
      rw [ite_eq_right (by have := he i; omega), Bool.xor_false]
    simp only [hperm_eq, hbit]
  have hbody_comm (gs : List UnitaryOracleGateCode)
      (hgs : ∀ g ∈ gs, match g with
        | .gate (_, _, t, cs) => n ≤ t ∧ ∀ c ∈ cs, n ≤ c
        | .oracle _ ctrl qs => (∀ c, ctrl = some c → n ≤ c) ∧ ∀ q ∈ qs, n ≤ q)
      (φ : Qubits W) :
      (ofOracleCodes W U gs).eval (P_iso φ) = P_iso ((ofOracleCodes W U gs).eval φ) := by
    induction gs generalizing φ with
    | nil => simp [ofOracleCodes_eq_filterMap]
    | cons g rest ih =>
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons]
      cases hopt : g.toPlacedGate? W U with
      | none => exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) φ
      | some pg' =>
        rw [Circuit.eval_cons, Circuit.eval_cons]
        have hg := hgs g List.mem_cons_self
        have hstep : pg'.eval (P_iso φ) = P_iso (pg'.eval φ) := by
          cases g with
          | gate pg =>
            rcases pg with ⟨ph, isH, t, cs⟩
            cases ph
            · refine hplaced_comm pg' (fun i => ?_) φ
              simp only [UnitaryOracleGateCode.toPlacedGate?_gate,
                    PhaseGateCode.toPlacedGate?] at hopt
              match isH, cs, hopt with
              | true, [], hopt =>
                obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                injection hopt with hopt; subst hopt; fin_cases i; exact hg.1
              | true, _ :: _, hopt => simp [GateCode.toPlacedGate?] at hopt
              | false, [], hopt =>
                obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                injection hopt with hopt; subst hopt; fin_cases i; exact hg.1
              | false, [c], hopt =>
                obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                injection hopt with hopt; subst hopt
                fin_cases i
                · exact hg.2 c List.mem_cons_self
                · exact hg.1
              | false, [c₁, c₂], hopt =>
                obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                injection hopt with hopt; subst hopt
                fin_cases i
                · exact hg.2 c₁ List.mem_cons_self
                · exact hg.2 c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact hg.1
              | false, _ :: _ :: _ :: _, hopt => simp [GateCode.toPlacedGate?] at hopt
            · simp only [UnitaryOracleGateCode.toPlacedGate?_gate,
                  PhaseGateCode.toPlacedGate?] at hopt
              match cs, hopt with
              | [], hopt =>
                obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                injection hopt with hopt; subst hopt
                exact hctrl_comm isH _ (fun i => by fin_cases i; exact hg.1) φ
              | [c], hopt =>
                obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                injection hopt with hopt; subst hopt
                refine hctrl_comm isH _ (fun i => ?_) φ
                fin_cases i
                · exact hg.2 c List.mem_cons_self
                · exact hg.1
              | _ :: _ :: _, hopt => simp at hopt
          | oracle kind ctrl qs =>
            refine hplaced_comm pg' (fun i => ?_) φ
            cases ctrl with
            | none =>
              simp only [
                UnitaryOracleGateCode.toPlacedGate?_oracle_none] at hopt
              obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
              injection hopt with hopt; subst hopt; exact hg.2 _ (List.getElem_mem i.2)
            | some c =>
              simp only [
                  UnitaryOracleGateCode.toPlacedGate?_oracle_some] at hopt
              obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
              injection hopt with hopt; subst hopt
              cases i using Fin.cases with
              | zero => exact hg.1 c rfl
              | succ i' => exact hg.2 _ (List.getElem_mem i'.2)
        rw [hstep]
        exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _
  -- Conclude: after `bodyGates`, applying `swapCodes oP` moves qubit `oP` (where `mask oP =
  -- false`!)
  -- to qubit `0`, so `measureProb` is identical for `x₁` and `x₂`!
  have hsw_cl : IsClassical W (swapCodes oP) := isClassical_swapCodes
    (by unfold oP llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos; omega)
    hoP_lt
  set φ₁ := (ofOracleCodes W U bodyGates).eval (embedState emb (inputState W x₁) ψ)
  have hφ₂ : (ofOracleCodes W U bodyGates).eval (embedState emb (inputState W x₂) ψ) =
      P_iso φ₁ := by
    rw [← hP_init, hbody_comm bodyGates hbody_ge]
  rw [hcast_lhs, hcast_rhs, hsplit_gates, ofOracleCodes_append, Circuit.eval_append,
    Circuit.eval_append, hφ₂, ofOracleCodes_embedClassicalCodes,
    Circuit.measureProb_eval_ofCodes hsw_cl, Circuit.measureProb_eval_ofCodes hsw_cl]
  -- Re-index `y ↦ perm y` on RHS: `classicalRun (swapCodes oP) (perm y) ∈ accepting W ↔
  -- classicalRun (swapCodes oP) y ∈ accepting W`!
  have hsw_iff (y : Fin W → Bool) :
      classicalRun (swapCodes oP) (perm y) ∈ accepting W ↔
        classicalRun (swapCodes oP) y ∈ accepting W := by
    rw [mem_accepting hW_pos, mem_accepting hW_pos,
      ← readBit_of_lt (classicalRun (swapCodes oP) (perm y)) hW_pos,
      ← readBit_of_lt (classicalRun (swapCodes oP) y) hW_pos,
      readBit_classicalRun_swapCodes (by
        unfold oP llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos
        omega) hoP_lt,
      readBit_classicalRun_swapCodes (by
        unfold oP llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos llpyHdrPos llpyRPos
        omega) hoP_lt,
      readBit_of_lt _ hoP_lt, readBit_of_lt _ hoP_lt]
    dsimp only [perm, Equiv.coe_fn_mk, mask]
    rw [ite_eq_right (by omega : ¬(oP < n)), Bool.xor_false]
  conv_rhs => rw [← Equiv.sum_comp perm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpy : perm (perm y) = y := perm.left_inv y
  simp only [P_iso, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, hpy, hsw_iff y]
  rfl

/-- Any two classical oracles agreeing on all queries of length `≤ M` induce identical circuits
for any `UniformUnitaryOracleVerifierFamily` of width `≤ M`! -/
private theorem verifier_classicalAcceptProb_eq_of_oracle_eq_le
    (V : UniformUnitaryOracleVerifierFamily) {O₁ O₂ : ClassicalOracle} {x w : List Bool}
    (hO : ∀ q : List Bool, q.length ≤ V.width x.length → O₁ q = O₂ q) :
    V.classicalAcceptProb (classicalPhaseOracle O₁) x w =
      V.classicalAcceptProb (classicalPhaseOracle O₂) x w := by
  let M := V.width x.length
  have hwf := V.wellFormed x.length
  have hlist : ∀ gs : List UnitaryOracleGateCode,
      (∀ g ∈ gs, g.WellFormed M) →
      ofOracleCodes M (classicalPhaseOracle O₁) gs =
        ofOracleCodes M (classicalPhaseOracle O₂) gs := by
    intro gs hgs
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons]
      have hrest :
          rest.filterMap (UnitaryOracleGateCode.toPlacedGate? M (classicalPhaseOracle O₁)) =
          rest.filterMap (UnitaryOracleGateCode.toPlacedGate? M (classicalPhaseOracle O₂)) :=
        ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
      have hhead : g.toPlacedGate? M (classicalPhaseOracle O₁) =
          g.toPlacedGate? M (classicalPhaseOracle O₂) := by
        cases g with
        | gate pg => rfl
        | oracle kind ctrl qs =>
          have hgwf := hgs _ List.mem_cons_self
          have hwf' : qs.Nodup ∧ ∀ u ∈ qs, u < M := by
            cases ctrl with
            | none =>
              rw [UnitaryOracleGateCode.wellFormed_oracle_none] at hgwf
              exact hgwf
            | some c =>
              rw [UnitaryOracleGateCode.wellFormed_oracle_some] at hgwf
              exact ⟨(List.nodup_cons.mp hgwf.1).2,
                fun u hu => hgwf.2 u (List.mem_cons_of_mem _ hu)⟩
          have hqlen : qs.length ≤ M := by
            have hsub : qs.toFinset ⊆ Finset.range M := fun u hu => by
              rw [Finset.mem_range]; exact hwf'.2 u (List.mem_toFinset.mp hu)
            have hcard : qs.toFinset.card ≤ M :=
              (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
            rwa [List.toFinset_card_of_nodup hwf'.1] at hcard
          have hop_eq : kind.apply (classicalPhaseOracle O₁ qs.length) =
              kind.apply (classicalPhaseOracle O₂ qs.length) := by
            rw [OracleOpKind.apply_classicalPhaseOracle, OracleOpKind.apply_classicalPhaseOracle]
            apply Subtype.ext; ext f g
            simp only [classicalPhaseOracle_apply]
            rw [hO (List.ofFn g) (by simpa [List.length_ofFn] using hqlen)]
          cases ctrl with
          | none => simp only [UnitaryOracleGateCode.toPlacedGate?_oracle_none, hop_eq]
          | some c => simp only [UnitaryOracleGateCode.toPlacedGate?_oracle_some, hop_eq]
      rw [hhead, hrest]
  simp only [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, oracleAcceptProb_eq]
  rw [hlist (V.gates x.length) hwf]

/-- Stage 8 of `llpyQMAVerifier` evaluates identically under two oracles `O1`, `O2` on any basis
ket `z` whose header and output qubits are clean, provided `O1` and `O2` agree on all Type-1
queries at level `n`. -/
private theorem llpyStep8Check_eval_eq_of_type1_eq {n : ℕ} {O1 O2 : ClassicalOracle}
    (hO_t1 : ∀ v : Fin (llpyWordBits n) → Bool,
      O1 (type1Query n (List.ofFn v)) = O2 (type1Query n (List.ofFn v)))
    (z : Fin (llpyVerifierWidth n) → Bool)
    (hbad : (∀ k < n + 2, readBit z (llpyHdrPos n + k) ≠ true) ∧
      readBit z (llpyOutPos n) ≠ true) :
    (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O1) (llpyStep8Check n)).eval
        (ket z) =
      (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O2) (llpyStep8Check n)).eval
        (ket z) := by
  let W := llpyVerifierWidth n
  let hP := llpyHdrPos n
  let eP := llpyEPos n
  let oP := llpyOutPos n
  let N := llpyWordBits n
  let setHdr : List GateCode := (List.range (n + 1)).map fun k => (false, hP + k, [])
  let qs : List ℕ :=
    (List.range (n + 2)).map (fun k => hP + k) ++ (List.range N).map (fun k => eP + k)
  have hpos : eP = n ∧ llpyRPos n = n + N ∧ hP = llpyRPos n + n ∧
      llpyDiffPos n = hP + (n + 2) ∧ llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧ llpyCPos n = llpyInPos n + (n + 1 + N) ∧
      oP = llpyCPos n + N ∧ llpyScrPos n = oP + 1 ∧
      W = llpyScrPos n + (n + 1 + 2 * N + (llpyDecCode n).1.length + 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    simp only [target_mk, controls_mk, List.all_nil, Bool.and_true]
    by_cases hp : hP ≤ p ∧ p < hP + (n + 1)
    · rw [ite_eq_left hp]
      have hfold := foldl_xor_range (n + 1) (p - hP)
        (fun k => decide (p = hP + k)) (readBit Z p)
        (fun k _ hne => by simp [show p ≠ hP + k by omega])
      rw [hfold, decide_eq_true (by omega : p - hP < n + 1),
        decide_eq_true (by omega : p = hP + (p - hP)), Bool.and_true, Bool.xor_true]
    · rw [ite_eq_right hp]
      have hfold := foldl_xor_range (n + 1) (n + 1)
        (fun k => decide (p = hP + k)) (readBit Z p)
        (fun k hk _ => by simp [show p ≠ hP + k by omega])
      rw [hfold, decide_eq_false (lt_irrefl _), Bool.false_and, Bool.xor_false]
  let z1 := classicalRun setHdr z
  have hoP_lt : oP < W := by omega
  have hz1_oP : z1 ⟨oP, hoP_lt⟩ = false := by
    rw [← readBit_of_lt z1 hoP_lt]
    dsimp only [z1]
    rw [hsetHdr_run, ite_eq_right (by omega)]
    exact Bool.eq_false_iff.mpr hbad.2
  let v : Fin N → Bool := fun k => readBit z1 (eP + k.1)
  have hq_eq : qs.map (readBit z1) = type1Query n (List.ofFn v) := by
    dsimp only [qs]
    rw [List.map_append, List.map_map, List.map_map]
    have h1 : ((List.range (n + 2)).map (readBit z1 ∘ fun k => hP + k)) =
        true :: (List.replicate n true ++ [false]) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      dsimp only [z1]
      rw [hsetHdr_run, Bool.eq_false_iff.mpr (hbad.1 k hk1)]
      by_cases hkn : k < n + 1
      · rw [ite_eq_left (by omega), Bool.not_false]
        cases k with
        | zero => rfl
        | succ k' =>
          rw [List.getElem_cons_succ, List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
      · have hkeq : k = n + 1 := by omega
        subst hkeq; rw [ite_eq_right (by omega)]
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]; simp
    have h2 : ((List.range N).map (readBit z1 ∘ fun k => eP + k)) = List.ofFn v := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp [v]
    rw [h1, h2]; simp [type1Query, List.append_assoc]
  have hqs_lt : ∀ q ∈ qs, q < W := fun q hq => by
    simp only [qs, List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega
  have hqs_nd : (oP :: qs).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_append.mpr ⟨(List.nodup_range).map fun a b h => by omega,
      (List.nodup_range).map fun a b h => by omega, ?_⟩⟩
    · intro hm; simp only [qs, List.mem_append, List.mem_map, List.mem_range] at hm
      rcases hm with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩ <;> omega
    · intro a ha b hb
      obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hk1 hk2; omega
  unfold llpyStep8Check
  rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
    ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
    eval_embedClassicalCodes_ket _ hsetHdr_cl, eval_embedClassicalCodes_ket _ hsetHdr_cl]
  change (ofOracleCodes W (classicalPhaseOracle O1)
    (embedClassicalCodes (setHdr ++ swapCodes oP))).eval
      ((ofOracleCodes W (classicalPhaseOracle O1) (oracleKickbackCodes oP qs)).eval (ket z1)) =
    (ofOracleCodes W (classicalPhaseOracle O2)
      (embedClassicalCodes (setHdr ++ swapCodes oP))).eval
      ((ofOracleCodes W (classicalPhaseOracle O2) (oracleKickbackCodes oP qs)).eval (ket z1))
  rw [eval_oracleKickbackCodes_ket O1 oP qs hoP_lt hqs_lt hqs_nd z1 hz1_oP,
    eval_oracleKickbackCodes_ket O2 oP qs hoP_lt hqs_lt hqs_nd z1 hz1_oP,
    hq_eq, hO_t1 v,
    eval_embedClassicalCodes_ket _ (IsClassical.append.mpr ⟨hsetHdr_cl, hsw_cl⟩),
    eval_embedClassicalCodes_ket _ (IsClassical.append.mpr ⟨hsetHdr_cl, hsw_cl⟩)]

/-- `llpyQMAVerifier` at length `n` only ever queries `type0Query n j` and `type1Query n v`, so
its expected acceptance probability under `llpyDistOracle b H` equals its single-level average
under `llpyOracle n (b n) (H n) r` (completely independent of `b m`, `H m` for all `m ≠ n`!). -/
theorem llpyQMAVerifier_distAcceptProb_eq_single (b : ℕ → Bool) (H : ∀ m, llpyHashType m)
    {n : ℕ} (hn : 1 ≤ n) {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (llpyQMAVerifier.witnessLength x.length)) :
    (llpyDistOracle b H).verifierAcceptProb llpyQMAVerifier x ψ =
      (∑ r : Fin n → Bool,
        llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n (b n) (H n) r)) x ψ) /
        ((2 : ℝ) ^ n) := by
  subst hx
  let n := x.length
  let W := llpyVerifierWidth n
  let M := llpyQMAVerifier.width n
  have hMW : M = W := rfl
  have hnM : n ≤ M := by have := llpyQMAVerifier.add_witnessLength_le n; omega
  let nFin : Fin (M + 1) := ⟨n, Nat.lt_succ_of_le hnM⟩
  let RAll := ∀ m : Fin (M + 1), Fin m.1 → Bool
  let RestIdx := {m : Fin (M + 1) // m ≠ nFin}
  let RRest := ∀ m : RestIdx, Fin m.1.1 → Bool
  let splitR : RAll ≃ RRest × (Fin n → Bool) :=
    { toFun := fun r => (fun m => r m.1, r nFin)
      invFun := fun p m => if h : m = nFin then h ▸ p.2 else p.1 ⟨m, h⟩
      left_inv := fun r => by
        funext m; dsimp only; by_cases h : m = nFin
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨rR, rn⟩ => by
        apply Prod.ext
        · funext m; simp [m.2]; rfl
        · simp }
  let extR (r : RAll) : ∀ m, Fin m → Bool :=
    fun m => if h : m ≤ M then r ⟨m, Nat.lt_succ_of_le h⟩ else fun _ => false
  -- Key claim: for EVERY `r : RAll`, running `llpyQMAVerifier` with `llpyGlobalOracle b H
  -- (extR r)` produces the EXACT same acceptance probability as running with
  -- `llpyOracle n (b n) (H n) (r nFin)`!
  -- Because `llpyVerifierGates n` ONLY makes oracle queries in Stage 1 (all `type0Query n j`!)
  -- and Stage 8 (all `type1Query n v`!), where the two classical oracles agree identically!
  have hpoint (r : RAll) :
      llpyQMAVerifier.acceptProb
          (classicalPhaseOracle (llpyGlobalOracle b H (extR r))) x ψ =
        llpyQMAVerifier.acceptProb
          (classicalPhaseOracle (llpyOracle n (b n) (H n) (r nFin))) x ψ := by
    let O1 := llpyGlobalOracle b H (extR r)
    let O2 := llpyOracle n (b n) (H n) (r nFin)
    have hrn_ext : extR r n = r nFin := by
      dsimp only [extR, nFin]; rw [dite_eq_left hnM]
    have hO_t0 (j : Fin n) : O1 (type0Query n j.1) = O2 (type0Query n j.1) := by
      dsimp only [O1, O2]
      rw [llpyGlobalOracle_type0, llpyOracle_type0, hrn_ext]
    have hO_t1 (v : Fin (llpyWordBits n) → Bool) :
        O1 (type1Query n (List.ofFn v)) = O2 (type1Query n (List.ofFn v)) := by
      dsimp only [O1, O2]
      rw [llpyGlobalOracle_type1 _ _ _ hn v, llpyOracle_type1 hn, hrn_ext]
    -- Show `(ofOracleCodes W (classicalPhaseOracle O1) (llpyVerifierGates n)).eval φ₀ =
    --       (ofOracleCodes W (classicalPhaseOracle O2) (llpyVerifierGates n)).eval φ₀`!
    let emb : Fin (llpyQMAVerifier.witnessLength n) ↪ Fin W := llpyQMAVerifier.witnessQubits n
    let φ₀ : Qubits W := embedState emb (inputState W x) ψ
    have hacc1 : llpyQMAVerifier.acceptProb (classicalPhaseOracle O1) x ψ =
        measureProb ((ofOracleCodes W (classicalPhaseOracle O1) (llpyVerifierGates n)).eval φ₀)
          (accepting W) := rfl
    have hacc2 : llpyQMAVerifier.acceptProb (classicalPhaseOracle O2) x ψ =
        measureProb ((ofOracleCodes W (classicalPhaseOracle O2) (llpyVerifierGates n)).eval φ₀)
          (accepting W) := rfl
    rw [hacc1, hacc2]
    refine congrArg (fun φ => measureProb φ (accepting W)) ?_
    -- Stage 1: agrees on every basis ket `ket (llpyWriteState n x e 0 0)`!
    have hO1_t0 : ∀ j : Fin n, O1 (type0Query n j.1) = r nFin j := fun j => by
      dsimp only [O1]; rw [llpyGlobalOracle_type0, hrn_ext]
    have hO2_t0 : ∀ j : Fin n, O2 (type0Query n j.1) = r nFin j := fun j =>
      llpyOracle_type0 _ _ _ j
    have hinit : φ₀ = ∑ e : Fin (llpyWordBits n) → Bool,
        ψ.ofLp e • ket (llpyWriteState n x e (fun _ => false) (fun _ => false)) := by
      dsimp only [φ₀]
      rw [embedState_eq_sum]
      exact Finset.sum_congr rfl fun e _ =>
        congrArg (fun z => ψ.ofLp e • ket z) (llpyWriteState_eq_glue rfl e).symm
    have hs1 : (ofOracleCodes W (classicalPhaseOracle O1) (llpyStep1LoadR n)).eval φ₀ =
        (ofOracleCodes W (classicalPhaseOracle O2) (llpyStep1LoadR n)).eval φ₀ := by
      rw [hinit, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, map_smul, eval_llpyStep1LoadR_ket hO1_t0 x e,
        eval_llpyStep1LoadR_ket hO2_t0 x e]
    -- Stages 2–7 contain ZERO oracle gates, so `O1` and `O2` act identically!
    let midG := llpyStep2Grover n ++ llpyStepHadE n ++ llpyStep4PrepDual n ++
      llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n
    have hmid_no_orc : ∀ g ∈ midG, ∀ kind ctrl qs, g ≠
      UnitaryOracleGateCode.oracle kind ctrl qs := by
      intro g hg kind ctrl qs hEq
      subst hEq
      simp only [midG, List.mem_append] at hg
      rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
      · unfold llpyStep2Grover at hg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with ((h | h) | hg) | (h | h)
        · cases h
        · cases h
        · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
          simp only [List.mem_append] at hg
          rcases hg with (hg | hg) | hg
          · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
        · cases h
        · cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
      · unfold llpyStep4PrepDual at hg
        split_ifs at hg
        · simp at hg
        · simp only [List.mem_append] at hg
          rcases hg with hg | hg
          · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp hg; cases h
    have hmid_eq : ofOracleCodes W (classicalPhaseOracle O1) midG =
        ofOracleCodes W (classicalPhaseOracle O2) midG := by
      have hgen : ∀ gs : List UnitaryOracleGateCode,
          (∀ g ∈ gs, ∀ kind ctrl qs, g ≠ .oracle kind ctrl qs) →
          ofOracleCodes W (classicalPhaseOracle O1) gs =
            ofOracleCodes W (classicalPhaseOracle O2) gs := by
        intro gs hgs
        induction gs with
        | nil => rfl
        | cons g rest ih =>
          simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons]
          have hrest :
              rest.filterMap (UnitaryOracleGateCode.toPlacedGate? W (classicalPhaseOracle O1)) =
              rest.filterMap (UnitaryOracleGateCode.toPlacedGate? W (classicalPhaseOracle O2)) :=
            ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
          rw [hrest]
          cases g with
          | gate pg => rfl
          | oracle kind ctrl qs => exact absurd rfl (hgs _ List.mem_cons_self kind ctrl qs)
      exact hgen midG hmid_no_orc
    -- Stage 8: `φPre` has `hdrPos = 0` and `outPos = 0`! On every basis ket with `hdrPos = 0` and
    -- `outPos = 0`, Stage 8 ONLY queries `type1Query n (List.ofFn v)`, where `O1 = O2`!
    -- Even better: `setHdr` writes `true :: 1^n 0` into `hdrPos` on every ket with `hdrPos = 0`,
    -- so `oracleKickbackCodes` evaluates identically under `O1` and `O2`!
    set φMid := (ofOracleCodes W (classicalPhaseOracle O2) midG).eval
      ((ofOracleCodes W (classicalPhaseOracle O2) (llpyStep1LoadR n)).eval φ₀)
    have hsplit : llpyVerifierGates n = llpyStep1LoadR n ++ midG ++ llpyStep8Check n := by
      unfold llpyVerifierGates midG; simp [List.append_assoc]
    have hsplit_eval (O : ClassicalOracle) :
        (ofOracleCodes W (classicalPhaseOracle O) (llpyVerifierGates n)).eval φ₀ =
          (ofOracleCodes W (classicalPhaseOracle O) (llpyStep8Check n)).eval
            ((ofOracleCodes W (classicalPhaseOracle O) midG).eval
              ((ofOracleCodes W (classicalPhaseOracle O) (llpyStep1LoadR n)).eval φ₀)) := by
      rw [hsplit]
      rw [ofOracleCodes_append W (classicalPhaseOracle O) (llpyStep1LoadR n ++ midG)
        (llpyStep8Check n), Circuit.eval_append]
      rw [ofOracleCodes_append W (classicalPhaseOracle O) (llpyStep1LoadR n) midG,
        Circuit.eval_append]
    rw [hsplit_eval O1, hsplit_eval O2, hs1, hmid_eq]
    -- Show `φMid` is supported on `{z | ∀ k < n + 2, readBit z (hdrPos + k) = false ∧ readBit z
    -- outPos = false}`!
    -- Actually, after Stage 1, `eval (llpyStep1LoadR n) φ₀ = ∑ e, ψ_e |ws n x e (r nFin) 0⟩`,
    -- which has `hdrPos = 0` and `outPos = 0`, and `midG` never touches `hdrPos` or `outPos`!
    have hMid_zero : ∀ z : Fin W → Bool,
        ((∃ k < n + 2, readBit z (llpyHdrPos n + k) = true) ∨ readBit z (llpyOutPos n) = true) →
        φMid.ofLp z = 0 := by
      have hs1_val : (ofOracleCodes W (classicalPhaseOracle O2) (llpyStep1LoadR n)).eval φ₀ =
          ∑ e : Fin (llpyWordBits n) → Bool,
            ψ.ofLp e • ket (llpyWriteState n x e (r nFin) (fun _ => false)) := by
        rw [hinit, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_smul, eval_llpyStep1LoadR_ket hO2_t0 x e]
      -- Helper: any gate list with no oracle gates whose targets avoid `q` preserves `{z | z q =
      -- false}`!
      have hpres (q : Fin W)
          (hq : ∀ g ∈ midG, match g with | .gate (_, _, t, _) => t ≠ q.1 | .oracle _ _ _ => True)
          (ψ0 : Qubits W) (hψ0 : ∀ z, z q = true → ψ0.ofLp z = 0) :
          ∀ z, z q = true →
            ((ofOracleCodes W (classicalPhaseOracle O2) midG).eval ψ0).ofLp z = 0 := by
        have hgen : ∀ gs : List UnitaryOracleGateCode,
            (∀ g ∈ gs, ∀ kind ctrl qs, g ≠ .oracle kind ctrl qs) →
            (∀ g ∈ gs, match g with | .gate (_, _, t, _) => t ≠ q.1 | .oracle _ _ _ => True) →
            ∀ (ψ' : Qubits W), (∀ z, z q = true → ψ'.ofLp z = 0) →
            ∀ z, z q = true →
              ((ofOracleCodes W (classicalPhaseOracle O2) gs).eval ψ').ofLp z = 0 := by
          intro gs
          induction gs with
          | nil => intro _ _ ψ' h z hz; simpa [ofOracleCodes_eq_filterMap] using h z hz
          | cons g rest ih =>
            intro hno ht ψ' hψ'
            simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons]
            cases hopt : g.toPlacedGate? W (classicalPhaseOracle O2) with
            | none =>
              exact ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
                (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')) ψ' hψ'
            | some pg' =>
              rw [Circuit.eval_cons]
              apply ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
                (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg'))
              intro z hz
              conv_lhs => rw [← sum_smul_ket ψ']
              simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
                Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_eq_zero fun u _ => ?_
              by_cases huq : u q = true
              · rw [hψ' u huq, zero_mul]
              · have huqf : u q = false := Bool.eq_false_iff.mpr huq
                cases g with
                | oracle kind ctrl qs => exact absurd rfl (hno _ List.mem_cons_self kind ctrl qs)
                | gate pg =>
                  rcases pg with ⟨ph, isH, t, cs⟩
                  have htg : t ≠ q.1 := ht _ List.mem_cons_self
                  suffices (pg'.eval (ket u)).ofLp z = 0 by rw [this, mul_zero]
                  cases ph
                  · simp only [UnitaryOracleGateCode.toPlacedGate?_gate,
                      PhaseGateCode.toPlacedGate?] at hopt
                    cases isH
                    · have ht_lt : t < W := by
                        have hwf := GateCode.isSome_toPlacedGate?_iff.mp (by rw [hopt]; rfl)
                        exact hwf.2.2 t List.mem_cons_self
                      rw [GateCode.eval_toPlacedGate_ket hopt ht_lt u, ket_apply]
                      have hne : Function.update u ⟨t, ht_lt⟩
                          (u ⟨t, ht_lt⟩ ^^ cs.all fun c => (List.ofFn u).getD c false) ≠ z := by
                        intro h
                        have hq_eq := congrFun h q
                        rw [Function.update_of_ne (fun hqt => htg (congrArg Fin.val hqt.symm)),
                          huqf, hz] at hq_eq
                        exact Bool.noConfusion hq_eq
                      rw [ite_eq_right hne.symm]
                    · cases cs with
                      | nil =>
                        have ht_lt : t < W := by
                          have hwf := GateCode.isSome_toPlacedGate?_iff.mp (by rw [hopt]; rfl)
                          exact hwf.1
                        rw [GateCode.eval_toPlacedGate_hadamard_ket hopt ht_lt u]
                        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
                          Pi.smul_apply, ket_apply, smul_eq_mul]
                        refine Finset.sum_eq_zero fun b _ => ?_
                        have hne : Function.update u ⟨t, ht_lt⟩ b ≠ z := by
                          intro h
                          have hq_eq := congrFun h q
                          rw [Function.update_of_ne (fun hqt => htg (congrArg Fin.val hqt.symm)),
                            huqf, hz] at hq_eq
                          exact Bool.noConfusion hq_eq
                        rw [ite_eq_right hne.symm, mul_zero]
                      | cons _ _ => simp [GateCode.toPlacedGate?] at hopt
                  · simp only [UnitaryOracleGateCode.toPlacedGate?_gate,
                      PhaseGateCode.toPlacedGate?] at hopt
                    have huz : u ≠ z := fun h => by
                      rw [h, hz] at huqf; exact Bool.noConfusion huqf
                    match cs, hopt with
                    | [], hopt =>
                      obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                      injection hopt with hopt; subst hopt
                      rw [PlacedGate.eval_ctrlPhase_ket, WithLp.ofLp_smul, Pi.smul_apply,
                        ket_apply, ite_eq_right huz.symm, smul_zero]
                    | [c], hopt =>
                      obtain ⟨_, hopt⟩ := Option.dite_none_right_eq_some.mp hopt
                      injection hopt with hopt; subst hopt
                      rw [PlacedGate.eval_ctrlPhase_ket, WithLp.ofLp_smul, Pi.smul_apply,
                        ket_apply, ite_eq_right huz.symm, smul_zero]
                    | _ :: _ :: _, hopt => simp at hopt
        exact hgen midG hmid_no_orc hq ψ0 hψ0
      have hmid_target : ∀ g ∈ midG, match g with
          | .gate (_, _, t, _) =>
              (∀ k < n + 2, t ≠ llpyHdrPos n + k) ∧ t ≠ llpyOutPos n
          | .oracle _ _ _ => True := by
        have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
            llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
            llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
            llpyInPos n = llpyMinusQ n + 1 ∧
            llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) ∧
            llpyOutPos n = llpyCPos n + llpyWordBits n ∧ llpyScrPos n = llpyOutPos n + 1 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        intro g hg
        simp only [midG, List.mem_append] at hg
        rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
        · unfold llpyStep2Grover at hg
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
          · exact ⟨fun k hk => by omega, by omega⟩
          · exact ⟨fun k hk => by omega, by omega⟩
          · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg; rw [List.mem_range] at hi
            have hbi : i * llpyBlockBits n + llpyBlockBits n ≤ llpyWordBits n := by
              have : i + 1 ≤ n := hi; unfold llpyWordBits; nlinarith
            simp only [List.mem_append] at hg
            rcases hg with (hg | hg) | hg
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
              exact ⟨fun k hk => by omega, by omega⟩
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
              simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
                or_false] at hc
              rcases hc with ((((hc | (rfl | hc)) | rfl) | (rfl | hc)) | hc)
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
                exact ⟨fun k hk => by omega, by omega⟩
              · exact ⟨fun k hk => by omega, by omega⟩
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
                exact ⟨fun k hk => by omega, by omega⟩
              · exact ⟨fun k hk => by omega, by omega⟩
              · exact ⟨fun k hk => by omega, by omega⟩
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
                exact ⟨fun k hk => by omega, by omega⟩
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
                exact ⟨fun k hk => by omega, by omega⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
              exact ⟨fun k hk => by omega, by omega⟩
          · exact ⟨fun k hk => by omega, by omega⟩
          · exact ⟨fun k hk => by omega, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
          exact ⟨fun k hk => by omega, by omega⟩
        · unfold llpyStep4PrepDual at hg
          split_ifs at hg with hn0
          · simp at hg
          · have hspec := llpyDualGenRref_spec hn
            simp only [List.mem_append] at hg
            rcases hg with hg | hg
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
              have hpN : p < llpyWordBits n := hspec.2.2.2.1 p hp
              exact ⟨fun k hk => by omega, by omega⟩
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
              obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp hc
              obtain ⟨col, hcol, hc⟩ := List.mem_flatMap.mp hc; rw [List.mem_range] at hcol
              split_ifs at hc
              · obtain rfl := List.mem_singleton.mp hc; exact ⟨fun k hk => by omega, by omega⟩
              · simp at hc
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
          exact ⟨fun k hk => by omega, by omega⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          simp only [List.mem_append] at hc
          rcases hc with (((hc | hc) | hc) | hc) | hc
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
            exact ⟨fun k hk => by omega, by omega⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
            exact ⟨fun k hk => by omega, by omega⟩
          · simp only [bitVecGadgetCodes_eq] at hc; simp only [List.mem_append] at hc
            rcases hc with (hc | hc) | hc
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨fun k hk => by omega, by omega⟩
            · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc; rw [List.mem_range] at hj
              simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hc
              rcases hc with (((rfl | hc) | rfl) | hc) | rfl
              · exact ⟨fun k hk => by omega, by omega⟩
              · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
                dsimp only [GateCode.shift]; exact ⟨fun k hk => by omega, by omega⟩
              · exact ⟨fun k hk => by omega, by omega⟩
              · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
                dsimp only [GateCode.shift]; exact ⟨fun k hk => by omega, by omega⟩
              · exact ⟨fun k hk => by omega, by omega⟩
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨fun k hk => by omega, by omega⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
            exact ⟨fun k hk => by omega, by omega⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj
            exact ⟨fun k hk => by omega, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
          exact ⟨fun k hk => by omega, by omega⟩
      intro z hz
      rcases hz with ⟨k, hk, hzk⟩ | hzo
      · have hlt : llpyHdrPos n + k < W := by
          unfold W llpyVerifierWidth llpyScrPos llpyOutPos llpyCPos llpyInPos llpyMinusQ llpyDiffPos
          omega
        rw [readBit_of_lt _ hlt] at hzk
        refine hpres ⟨llpyHdrPos n + k, hlt⟩ (fun g hg => ?_) _ (fun u hu => ?_) z hzk
        · have h1 := hmid_target g hg
          cases g with | gate pg => exact (h1.1 k hk) | oracle _ _ _ => trivial
        · rw [hs1_val]; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, ket_apply]
          refine Finset.sum_eq_zero fun e _ => ?_
          have hne : llpyWriteState n x e (r nFin) (fun _ => false) ≠ u := fun h => by
            have hb := congrArg (fun f => readBit f (llpyHdrPos n + k)) h
            rw [readBit_llpyWriteState, readBit_of_lt _ hlt, hu] at hb
            have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
                llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
                llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
                llpyInPos n = llpyMinusQ n + 1 ∧
                llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            simp [show ¬(llpyHdrPos n + k < n) by omega,
              show ¬(llpyEPos n ≤ llpyHdrPos n + k ∧
                llpyHdrPos n + k < llpyEPos n + llpyWordBits n) by omega,
              show ¬(llpyRPos n ≤ llpyHdrPos n + k ∧ llpyHdrPos n + k < llpyRPos n + n) by omega,
              show ¬(llpyCPos n ≤ llpyHdrPos n + k ∧
                llpyHdrPos n + k < llpyCPos n + llpyWordBits n) by omega] at hb
          rw [ite_eq_right hne.symm, mul_zero]
      · have hlt : llpyOutPos n < W := by unfold W llpyVerifierWidth llpyScrPos; omega
        rw [readBit_of_lt _ hlt] at hzo
        refine hpres ⟨llpyOutPos n, hlt⟩ (fun g hg => ?_) _ (fun u hu => ?_) z hzo
        · have h1 := hmid_target g hg
          cases g with | gate pg => exact h1.2 | oracle _ _ _ => trivial
        · rw [hs1_val]; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, ket_apply]
          refine Finset.sum_eq_zero fun e _ => ?_
          have hne : llpyWriteState n x e (r nFin) (fun _ => false) ≠ u := fun h => by
            have hb := congrArg (fun f => readBit f (llpyOutPos n)) h
            rw [readBit_llpyWriteState, readBit_of_lt _ hlt, hu] at hb
            have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
                llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
                llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
                llpyInPos n = llpyMinusQ n + 1 ∧
                llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) ∧
                llpyOutPos n = llpyCPos n + llpyWordBits n :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            simp [show ¬(llpyOutPos n < n) by omega,
              show ¬(llpyEPos n ≤ llpyOutPos n ∧
                llpyOutPos n < llpyEPos n + llpyWordBits n) by omega,
              show ¬(llpyRPos n ≤ llpyOutPos n ∧ llpyOutPos n < llpyRPos n + n) by omega,
              show ¬(llpyCPos n ≤ llpyOutPos n ∧
                llpyOutPos n < llpyCPos n + llpyWordBits n) by omega] at hb
          rw [ite_eq_right hne.symm, mul_zero]
    -- Now Stage 8 agrees on every `z` in the support of `φMid`!
    change (ofOracleCodes W (classicalPhaseOracle O1) (llpyStep8Check n)).eval φMid =
      (ofOracleCodes W (classicalPhaseOracle O2) (llpyStep8Check n)).eval φMid
    conv_lhs => rw [← sum_smul_ket φMid]
    conv_rhs => rw [← sum_smul_ket φMid]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hbad : (∃ k < n + 2, readBit z (llpyHdrPos n + k) = true) ∨
      readBit z (llpyOutPos n) = true
    · rw [hMid_zero z hbad, zero_smul, zero_smul]
    · push Not at hbad
      exact congrArg (φMid.ofLp z • ·) (llpyStep8Check_eval_eq_of_type1_eq hO_t1 z hbad)
  -- Average `hpoint` over `RAll ≃ RRest × (Fin n → Bool)`!
  have hdef : (llpyDistOracle b H).verifierAcceptProb llpyQMAVerifier x ψ =
      (∑ r : RAll,
        llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyGlobalOracle b H (extR r))) x ψ) /
        (Fintype.card RAll : ℝ) := rfl
  rw [hdef]
  simp_rw [hpoint]
  have hcard : (Fintype.card RAll : ℝ) = (Fintype.card RRest : ℝ) * ((2 : ℝ) ^ n) := by
    have h1 : Fintype.card RAll = Fintype.card RRest * Fintype.card (Fin n → Bool) := by
      rw [Fintype.card_congr splitR, Fintype.card_prod]
    rw [h1, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [← Equiv.sum_comp splitR.symm, Fintype.sum_prod_type, hcard]
  have hfn (rR : RRest) (rn : Fin n → Bool) : splitR.symm (rR, rn) nFin = rn := by simp [splitR]
  simp_rw [hfn]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_mul_left _ _
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card RRest : ℝ) ≠ 0)]

/-! ### 2. Theorem 5.3: `∃ D, QMA^D ⊄ polyQCPH^D` -/

/-- Canonical `llpyWitnessState m Hm` cast to the witness length of `List.replicate m true`. -/
private noncomputable def llpyRepWit (m : ℕ) (Hm : llpyHashType m) :
    Qubits (llpyQMAVerifier.witnessLength (List.replicate m true).length) :=
  List.length_replicate ▸ (llpyWitnessState m Hm : Qubits (llpyQMAVerifier.witnessLength m))

/-- Stage state for the deterministic `Nat.rec` diagonalization proving Theorem 5.3. -/
private structure DistDiagStage where
  cutoff : ℕ
  b : ℕ → Bool
  H : ∀ m, llpyHashType m
  falseAbove : ∀ m ≥ cutoff, b m = false
  qmaGood : ∀ m, b m = true → 1 ≤ m ∧
    (2 : ℝ) / 3 ≤
      (∑ r : Fin m → Bool,
        llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle m true (H m) r))
          (List.replicate m true) (llpyRepWit m (H m))) / ((2 : ℝ) ^ m)

/-- Existence of a valid length `n ≥ max st.cutoff 100` and hash family `Hn : llpyHashType n`
satisfying both `QMA` completeness `≥ 2/3` and uniform `polyQCPH` indistinguishability `< 1/7`
for triple `(i, p, V)` (whenever `∀ m, V.witnessLength m = m^i * p.eval m`). -/
private theorem exists_distDiag_choice (st : DistDiagStage) (i : ℕ) (p : Polynomial ℕ)
    (V : UniformUnitaryOracleVerifierFamily)
    (hwit : ∀ m, V.witnessLength m = m ^ i * p.eval m) :
    ∃ (n : ℕ) (Hn : llpyHashType n),
      max (max st.cutoff 100) 1 ≤ n ∧
      (2 : ℝ) / 3 ≤
        (∑ r : Fin n → Bool,
          llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true Hn r))
            (List.replicate n true) (llpyRepWit n Hn)) / ((2 : ℝ) ^ n) ∧
      ∀ w : Fin (V.witnessLength n) → Bool,
        let b0 := Function.update st.b n false
        let b1 := Function.update st.b n true
        let H_at : ∀ m, llpyHashType m := fun m => if h : m = n then h ▸ Hn else st.H m
        |(llpyDistOracle b1 H_at).classicalVerifierAcceptProb V (List.replicate n true)
          (List.ofFn w) -
          (llpyDistOracle b0 st.H).classicalVerifierAcceptProb V (List.replicate n true)
            (List.ofFn w)| <
          (1 : ℝ) / 7 := by
  let Ps : Polynomial ℕ := Polynomial.X ^ i * p
  have hWle : ∀ m, V.witnessLength m ≤ Ps.eval m := fun m => by
    rw [hwit m]; simp [Ps]
  obtain ⟨_, N1, hN1⟩ := llpy_lemma52_item1 (Polynomial.C 3)
  obtain ⟨N2, hN2⟩ := llpy_distOracle_acceptProb_tail V Ps (Polynomial.C 6) hWle
  let n := max (max (max st.cutoff 100) 1) (max N1 N2)
  have hn_cut : max (max st.cutoff 100) 1 ≤ n := le_max_left _ _
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbad1 := hN1 n hn1 (List.replicate n true) List.length_replicate
  have hbad2 := hN2 n hn2 st.b st.H (List.replicate n true) List.length_replicate
  dsimp only at hbad2
  simp only [Polynomial.eval_C] at hbad1 hbad2
  -- Show `Bad1 ∪ Bad2 ≠ Finset.univ` since `(Bad1.card + Bad2.card) / card H ≤ 1/4 + 2^{-(n+4)} <
  -- 1`!
  let Bad1 := Finset.univ.filter fun Hn : llpyHashType n =>
    (∑ r : Fin n → Bool,
      llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true Hn r))
        (List.replicate n true) (llpyRepWit n Hn)) / ((2 : ℝ) ^ n) < 1 - ((3 + 1 : ℕ) : ℝ)⁻¹
  let Bad2 := Finset.univ.filter fun Hn : llpyHashType n =>
    ∃ w : Fin (V.witnessLength n) → Bool,
      ((6 + 1 : ℕ) : ℝ)⁻¹ ≤
        |(llpyDistOracle (Function.update st.b n true)
              (fun m => if h : m = n then h ▸ Hn else st.H m)).classicalVerifierAcceptProb
            V (List.replicate n true) (List.ofFn w) -
          (llpyDistOracle (Function.update st.b n false) st.H).classicalVerifierAcceptProb
            V (List.replicate n true) (List.ofFn w)|
  have hcardH_pos : (0 : ℝ) < (Fintype.card (llpyHashType n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hlt1 : (((Bad1 ∪ Bad2).card : ℝ) / (Fintype.card (llpyHashType n) : ℝ)) < 1 := by
    have hunion : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad1 Bad2
    have hpow : ((2 : ℝ)⁻¹) ^ (n + 4) ≤ (2 : ℝ)⁻¹ := by
      calc ((2 : ℝ)⁻¹) ^ (n + 4) ≤ ((2 : ℝ)⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = (2 : ℝ)⁻¹ := pow_one _
    have h1 : (Bad1.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ) ≤ (4 : ℝ)⁻¹ := by
      have h1' : (Bad1.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ) ≤ ((3 + 1 : ℕ) : ℝ)⁻¹ :=
        hbad1
      norm_num at h1' ⊢
      exact h1'
    have h2 : (Bad2.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ) ≤ (2 : ℝ)⁻¹ :=
      hbad2.trans hpow
    calc ((Bad1 ∪ Bad2).card : ℝ) / (Fintype.card (llpyHashType n) : ℝ)
        ≤ ((Bad1.card : ℝ) + (Bad2.card : ℝ)) / (Fintype.card (llpyHashType n) : ℝ) :=
          div_le_div_of_nonneg_right hunion hcardH_pos.le
      _ = (Bad1.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ) +
          (Bad2.card : ℝ) / (Fintype.card (llpyHashType n) : ℝ) := add_div _ _ _
      _ < 1 := by linarith
  have hne_univ : Bad1 ∪ Bad2 ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ, div_self hcardH_pos.ne'] at hlt1; exact lt_irrefl 1 hlt1
  have hex : ∃ Hn : llpyHashType n, Hn ∉ Bad1 ∪ Bad2 := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨Hn, hHn⟩ := hex
  rw [Finset.mem_union, not_or] at hHn
  have hgood1 : (2 : ℝ) / 3 ≤ (∑ r : Fin n → Bool,
      llpyQMAVerifier.acceptProb (classicalPhaseOracle (llpyOracle n true Hn r))
        (List.replicate n true) (llpyRepWit n Hn)) / ((2 : ℝ) ^ n) := by
    have h := hHn.1
    simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h
    norm_num at h
    linarith
  have hgood2 : ∀ w : Fin (V.witnessLength n) → Bool,
      |(llpyDistOracle (Function.update st.b n true)
            (fun m => if h : m = n then h ▸ Hn else st.H m)).classicalVerifierAcceptProb
          V (List.replicate n true) (List.ofFn w) -
        (llpyDistOracle (Function.update st.b n false) st.H).classicalVerifierAcceptProb
          V (List.replicate n true) (List.ofFn w)| < (1 : ℝ) / 7 := by
    have h := hHn.2
    simp only [Bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at h
    intro w
    have hw := h w
    norm_num at hw
    exact hw
  exact ⟨n, Hn, hn_cut, hgood1, hgood2⟩

/-- One diagonalization step against triple `(i, p, V)` for Theorem 5.3. -/
private noncomputable def distDiagNextStage (st : DistDiagStage) (i : ℕ) (p : Polynomial ℕ)
    (V : UniformUnitaryOracleVerifierFamily) : DistDiagStage :=
  @dite _ (∀ m, V.witnessLength m = m ^ i * p.eval m) (Classical.propDecidable _)
    (fun hwit =>
      let ex := exists_distDiag_choice st i p V hwit
      let n := ex.choose
      let Hn := ex.choose_spec.choose
      let b1 := Function.update st.b n true
      let H1 : ∀ m, llpyHashType m := fun m => if h : m = n then h ▸ Hn else st.H m
      let branch := Alternation true (List.replicate (n ^ i) (p.eval n))
        (fun w => (1 : ℝ) / 2 < (llpyDistOracle b1 H1).classicalVerifierAcceptProb V
          (List.replicate n true) w)
      let b' : ℕ → Bool := @ite _ branch (Classical.propDecidable _) st.b b1
      let H' : ∀ m, llpyHashType m := @ite _ branch (Classical.propDecidable _) st.H H1
      { cutoff := max (n + 1) (V.width n + 1)
        b := b'
        H := H'
        falseAbove := fun m hm => by
          have hcut : st.cutoff ≤ n :=
            le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ex.choose_spec.choose_spec.1
          dsimp only [b', b1]
          split_ifs
          · exact st.falseAbove m (by omega)
          · rw [Function.update_of_ne (by omega : m ≠ n)]
            exact st.falseAbove m (by omega)
        qmaGood := fun m hm => by
          dsimp only [b', H', b1, H1] at hm ⊢
          split_ifs at hm ⊢ with hbr
          · exact st.qmaGood m hm
          · by_cases hmn : m = n
            · subst hmn
              simp only [↓reduceDIte]
              exact ⟨le_trans (le_max_right _ _) ex.choose_spec.choose_spec.1,
                ex.choose_spec.choose_spec.2.1⟩
            · rw [Function.update_of_ne hmn] at hm
              simp only [hmn, ↓reduceDIte]
              exact st.qmaGood m hm })
    (fun _ =>
      { cutoff := st.cutoff + 1
        b := st.b
        H := st.H
        falseAbove := fun m hm => st.falseAbove m (by omega)
        qmaGood := st.qmaGood })

/-- **Theorem 5.3** (`arXiv:2504.19470`): There exists a distributional oracle `D` relative to
which `QMA^D ⊄ polyQCPH^D` (proved both for decision languages and for promise problems). -/
theorem exists_distributionalOracle_QMA_not_subset_polyQCPH :
    ∃ D : DistributionalOracle,
      ¬(QMAWithDistOracle D ⊆ PolyQCPHWithDistOracle D) ∧
      ¬(PromiseQMAWithDistOracle D ⊆ PromisePolyQCPHWithDistOracle D) := by
  classical
  have : Countable UniformUnitaryOracleVerifierFamily :=
    countable_uniformUnitaryOracleVerifierFamily
  have : Countable (Polynomial ℕ) :=
    Function.Injective.countable
      (f := fun p : Polynomial ℕ => (List.range (p.natDegree + 1)).map p.coeff) fun p q h => by
        ext k
        have hlen : p.natDegree = q.natDegree := by
          have := congrArg List.length h; simp at this; omega
        by_cases hk : k < p.natDegree + 1
        · have := congrArg (fun l => l[k]?) h
          rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hk,
            List.getElem?_range (by omega)] at this
          exact Option.some.inj this
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let Triple := ℕ × Polynomial ℕ × UniformUnitaryOracleVerifierFamily
  have : Countable Triple := inferInstance
  have : Nonempty Triple := ⟨(0, 0, llpyQMAVerifier)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Triple
  let initStage : DistDiagStage :=
    { cutoff := 1
      b := fun _ => false
      H := fun _ _ _ => false
      falseAbove := fun _ _ => rfl
      qmaGood := fun _ h => by simp at h }
  let stages : ℕ → DistDiagStage := Nat.rec initStage fun k st =>
    let (i, p, V) := enum k
    distDiagNextStage st i p V
  have hmono_cut (k : ℕ) : (stages k).cutoff < (stages (k + 1)).cutoff := by
    change (stages k).cutoff < (let (i, p, V) := enum k; distDiagNextStage (stages k) i p V).cutoff
    rcases enum k with ⟨i, p, V⟩
    dsimp only [distDiagNextStage]
    by_cases hwit : ∀ m, V.witnessLength m = m ^ i * p.eval m
    · rw [dite_eq_left hwit]
      dsimp only
      have hcut : (stages k).cutoff ≤ (exists_distDiag_choice (stages k) i p V hwit).choose :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
          (exists_distDiag_choice (stages k) i p V hwit).choose_spec.choose_spec.1
      omega
    · rw [dite_eq_right hwit]; dsimp only; omega
  have hcut_ge (k : ℕ) : k < (stages k).cutoff := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact lt_of_le_of_lt ih (hmono_cut k)
  have hcut_le {a b : ℕ} (hab : a ≤ b) : (stages a).cutoff ≤ (stages b).cutoff := by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ihm => exact ihm.trans (le_of_lt (hmono_cut m))
  have hstab_step (k m : ℕ) (hm : m < (stages k).cutoff) :
      (stages (k + 1)).b m = (stages k).b m ∧ (stages (k + 1)).H m = (stages k).H m := by
    change (let (i, p, V) := enum k; distDiagNextStage (stages k) i p V).b m = (stages k).b m ∧
      (let (i, p, V) := enum k; distDiagNextStage (stages k) i p V).H m = (stages k).H m
    rcases enum k with ⟨i, p, V⟩
    dsimp only [distDiagNextStage]
    by_cases hwit : ∀ m, V.witnessLength m = m ^ i * p.eval m
    · rw [dite_eq_left hwit]
      dsimp only
      have hcut : (stages k).cutoff ≤ (exists_distDiag_choice (stages k) i p V hwit).choose :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
          (exists_distDiag_choice (stages k) i p V hwit).choose_spec.choose_spec.1
      have hne : m ≠ (exists_distDiag_choice (stages k) i p V hwit).choose := by omega
      constructor
      · split_ifs
        · rfl
        · exact Function.update_of_ne hne _ _
      · split_ifs
        · rfl
        · exact dite_eq_right hne
    · rw [dite_eq_right hwit]; exact ⟨rfl, rfl⟩
  have hstab (k j m : ℕ) (hkj : k ≤ j) (hm : m < (stages k).cutoff) :
      (stages j).b m = (stages k).b m ∧ (stages j).H m = (stages k).H m := by
    induction hkj with
    | refl => exact ⟨rfl, rfl⟩
    | @step j hkj ih =>
      have h1 := hstab_step j m (lt_of_lt_of_le hm (hcut_le hkj))
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
  -- Define limit oracle parameters `b_fin` and `H_fin`, and limit distributional oracle `D`!
  let b_fin : ℕ → Bool := fun m => (stages m).b m
  let H_fin : ∀ m, llpyHashType m := fun m => (stages m).H m
  let D : DistributionalOracle := llpyDistOracle b_fin H_fin
  have hfin_agree (k m : ℕ) (hm : m < (stages k).cutoff) :
      b_fin m = (stages k).b m ∧ H_fin m = (stages k).H m := by
    rcases le_or_gt k m with hkm | hmk
    · exact hstab k m m hkm hm
    · have hlt : m < (stages m).cutoff := hcut_ge m
      have h1 := hstab m k m (le_of_lt hmk) hlt
      exact ⟨h1.1.symm, h1.2.symm⟩
  -- The diagonal language `L_diag := {x | b_fin x.length = true}` lies in `QMA^D`!
  let L_diag : Set (List Bool) := {x | b_fin x.length = true}
  have hL_qma : L_diag ∈ QMAWithDistOracle D := by
    refine ⟨llpyQMAVerifier, fun x hx => ?_, fun x hx ψ _ => ?_⟩
    · have hbm : (stages x.length).b x.length = true := hx
      obtain ⟨hn1, hgood⟩ := (stages x.length).qmaGood x.length hbm
      let wit : Qubits (llpyQMAVerifier.witnessLength x.length) :=
        llpyWitnessState x.length (H_fin x.length)
      refine ⟨wit, norm_llpyWitnessState _ _, ?_⟩
      rw [llpyQMAVerifier_distAcceptProb_eq_single b_fin H_fin hn1 rfl wit]
      have heq_x (r : Fin x.length → Bool) :
          llpyQMAVerifier.acceptProb
              (classicalPhaseOracle (llpyOracle x.length (b_fin x.length) (H_fin x.length) r)) x
              wit =
            llpyQMAVerifier.acceptProb
              (classicalPhaseOracle (llpyOracle x.length true ((stages x.length).H x.length) r))
              (List.replicate x.length true) (llpyRepWit x.length ((stages x.length).H x.length)) :=
        by
        have hbf : b_fin x.length = true := hx
        rw [hbf]
        exact llpyQMAVerifier_acceptProb_eq_of_length_eq
          (classicalPhaseOracle (llpyOracle x.length true ((stages x.length).H x.length) r))
          (List.length_replicate (n := x.length) (a := true)).symm wit
      simp_rw [heq_x]
      exact hgood
    · have hbf : b_fin x.length = false := Bool.eq_false_iff.mpr hx
      rw [llpy_distOracle_qma_good_H.1 b_fin H_fin x.length hbf x rfl ψ]
      norm_num
  -- Show `L_diag ∉ PolyQCPHWithDistOracle D`!
  have hL_not_poly : L_diag ∉ PolyQCPHWithDistOracle D := by
    intro hmem
    rw [mem_PolyQCPHWithDistOracle_iff, mem_PromisePolyQCPHWithDistOracle_iff]
      at hmem
    rcases hmem with ⟨i, p, V, hwit, hyes, hno⟩
    obtain ⟨k, hk⟩ := henum (i, p, V)
    set st := stages k
    have hstage_succ : stages (k + 1) = distDiagNextStage st i p V := by
      change (let (i', p', V') := enum k; distDiagNextStage st i' p' V') = _
      rw [hk]
    set ex := exists_distDiag_choice st i p V hwit
    set n := ex.choose
    set Hn := ex.choose_spec.choose
    have hn_ge : max (max st.cutoff 100) 1 ≤ n := ex.choose_spec.choose_spec.1
    have hgap := ex.choose_spec.choose_spec.2.2
    have hcut_next : (stages (k + 1)).cutoff = max (n + 1) (V.width n + 1) := by
      rw [hstage_succ]; dsimp only [distDiagNextStage]; rw [dite_eq_left hwit]
    -- Any query `q` of length `≤ V.width n` sees identical oracles in `D` and `stages (k + 1)`!
    let Dnext : DistributionalOracle := llpyDistOracle (stages (k + 1)).b (stages (k + 1)).H
    have hD_congr (w : List Bool) :
        D.classicalVerifierAcceptProb V (List.replicate n true) w =
          Dnext.classicalVerifierAcceptProb V (List.replicate n true) w := by
      let M := V.width (List.replicate n true).length
      let RAll := ∀ m : Fin (M + 1), Fin m.1 → Bool
      let extR (r : RAll) : ∀ m, Fin m → Bool :=
        fun m => if h : m ≤ M then r ⟨m, Nat.lt_succ_of_le h⟩ else fun _ => false
      have hdef1 : D.classicalVerifierAcceptProb V (List.replicate n true) w =
          (∑ r : RAll, V.classicalAcceptProb
            (classicalPhaseOracle (llpyGlobalOracle b_fin H_fin (extR r)))
            (List.replicate n true) w) / (Fintype.card RAll : ℝ) := rfl
      have hdef2 : Dnext.classicalVerifierAcceptProb V (List.replicate n true) w =
          (∑ r : RAll, V.classicalAcceptProb
            (classicalPhaseOracle
              (llpyGlobalOracle (stages (k + 1)).b (stages (k + 1)).H (extR r)))
            (List.replicate n true) w) / (Fintype.card RAll : ℝ) := rfl
      rw [hdef1, hdef2]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      refine verifier_classicalAcceptProb_eq_of_oracle_eq_le V fun q hq => ?_
      have hlen_x : (List.replicate n true).length = n := List.length_replicate
      rw [hlen_x] at hq
      cases q with
      | nil => rfl
      | cons tag rest =>
        cases tag
        · rfl
        · simp only [llpyGlobalOracle_true]
          cases hp : parseUnaryStrict rest with
          | none => rfl
          | some p' =>
            rcases p' with ⟨m, v⟩
            have hplen := parseUnaryStrict_length hp
            have hmlt : m < (stages (k + 1)).cutoff := by
              rw [hcut_next]
              have : m < (true :: rest).length := by simp only [List.length_cons]; omega
              omega
            obtain ⟨hb_eq, hH_eq⟩ := hfin_agree (k + 1) m hmlt
            dsimp only
            rw [hb_eq, hH_eq]
    have hlen_mono : ∀ (q0 : Bool) (ns : List ℕ) (P Q : List Bool → Prop),
        (∀ w, w.length = ns.sum → P w → Q w) →
        Alternation q0 ns P → Alternation q0 ns Q := by
      intro q0 ns
      induction ns generalizing q0 with
      | nil => intro P Q hPQ hP; exact hPQ [] rfl hP
      | cons r rs ih =>
        intro P Q hPQ hP
        cases q0
        · exact fun w hw => ih true _ _ (fun v hv => hPQ (w ++ v) (by simp [hw, hv])) (hP w hw)
        · obtain ⟨w, hw, hP'⟩ := hP
          exact ⟨w, hw, ih false _ _ (fun v hv => hPQ (w ++ v) (by simp [hw, hv])) hP'⟩
    let b1 := Function.update st.b n true
    let H1 : ∀ m, llpyHashType m := fun m => if h : m = n then h ▸ Hn else st.H m
    let branch := Alternation true (List.replicate (n ^ i) (p.eval n))
      (fun w => (1 : ℝ) / 2 < (llpyDistOracle b1 H1).classicalVerifierAcceptProb V
        (List.replicate n true) w)
    have hnext_b : (stages (k + 1)).b = if branch then st.b else b1 := by
      rw [hstage_succ]; dsimp only [distDiagNextStage]; rw [dite_eq_left hwit]
    have hnext_H : (stages (k + 1)).H = if branch then st.H else H1 := by
      rw [hstage_succ]; dsimp only [distDiagNextStage]; rw [dite_eq_left hwit]
    have hbn_eq : b_fin n = (stages (k + 1)).b n :=
      (hfin_agree (k + 1) n (by rw [hcut_next]; omega)).1
    have hst_n_false : st.b n = false :=
      st.falseAbove n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge)
    have hst_b0 : Function.update st.b n false = st.b :=
      Function.update_eq_self_iff.mpr hst_n_false.symm
    let x := List.replicate n true
    have hx_len : x.length = n := List.length_replicate
    by_cases hbr : branch
    · -- Branch 1: `b_fin n = false`, so `x ∉ L_diag`, while `Dnext = llpyDistOracle st.b st.H`.
      have hx_no : x ∉ L_diag := by
        change b_fin x.length ≠ true
        rw [hx_len, hbn_eq, hnext_b, ite_eq_left hbr, hst_n_false]
        decide
      have hno_x := hno x hx_no
      rw [hx_len] at hno_x
      have hcontra : Alternation true (List.replicate (n ^ i) (p.eval n))
          (fun w => ¬(D.classicalVerifierAcceptProb V x w ≤ 1 / 3)) := by
        refine hlen_mono true _ _ _ (fun w hw hgt => ?_) hbr
        rw [List.sum_replicate, smul_eq_mul, ← hwit n] at hw
        let wf : Fin (V.witnessLength n) → Bool := fun j => w[j.1]'(hw.symm ▸ j.2)
        have hwf : List.ofFn wf = w :=
          List.ext_getElem (by simp [hw]) fun j _ _ => by simp [wf]
        have hlt : |(llpyDistOracle b1 H1).classicalVerifierAcceptProb V x w -
            (llpyDistOracle st.b st.H).classicalVerifierAcceptProb V x w| < (1 : ℝ) / 7 := by
          rw [← hst_b0, ← hwf]
          exact hgap wf
        have hDeq : D.classicalVerifierAcceptProb V x w =
            (llpyDistOracle st.b st.H).classicalVerifierAcceptProb V x w := by
          rw [hD_congr w]; dsimp only [Dnext]; rw [hnext_b, hnext_H, ite_eq_left hbr,
            ite_eq_left hbr]
        rw [hDeq, not_le]
        linarith [(abs_sub_lt_iff.mp hlt).1]
      exact (not_alternation (q := false)).mpr hcontra hno_x
    · -- Branch 2: `b_fin n = true`, so `x ∈ L_diag`, while `Dnext = llpyDistOracle b1 H1`.
      have hx_yes : x ∈ L_diag := by
        change b_fin x.length = true
        rw [hx_len, hbn_eq, hnext_b, ite_eq_right hbr]
        simp [b1]
      have hyes_x := hyes x hx_yes
      rw [hx_len] at hyes_x
      have hbr_true : branch := by
        refine hlen_mono true _ _ _ (fun w _ hge => ?_) hyes_x
        have hDeq : D.classicalVerifierAcceptProb V x w =
            (llpyDistOracle b1 H1).classicalVerifierAcceptProb V x w := by
          rw [hD_congr w]; dsimp only [Dnext]; rw [hnext_b, hnext_H, ite_eq_right hbr,
            ite_eq_right hbr]
        rw [hDeq] at hge
        linarith
      exact hbr hbr_true
  exact ⟨D, fun hsub => hL_not_poly (hsub hL_qma), fun hsub => hL_not_poly (hsub hL_qma)⟩

end Papers.arxiv_2504_19470
