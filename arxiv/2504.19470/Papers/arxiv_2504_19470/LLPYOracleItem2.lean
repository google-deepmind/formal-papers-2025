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

public import Papers.arxiv_2504_19470.LLPYOracleDefs
public import Papers.arxiv_2504_19470.QuantumHybrid

import CslibFrontier.Probability.BoundedDifferences
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 `[LLPY24]` Classical-Witness Lower Bound (Lemma 5.2, Item 2)

This module proves **Lemma 5.2, Item 2** (`[LLPY24]` Lemma 6.1, item 2) of Agarwal and Kundu,
*Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`), together with the
uniform-over-all-classical-witnesses query-weight tail bound used in **Theorem 5.3**.

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpyQueryWeight`: total squared query amplitude on `v` when a
  quantum oracle circuit runs against a base classical oracle `O₀`.
* `Papers.arxiv_2504_19470.LLPY.abs_measureProb_sub_le_sqrt_llpyQueryWeight`: classical-oracle
  BBBV hybrid bound for oracles differing on `{type1Query n (List.ofFn v) | llpyRelation n H v r}`.
* `Papers.arxiv_2504_19470.LLPY.card_heavy_primal_codewords_le`: Case-B folded Reed–Solomon
  list-recovery cardinality bound (`≤ q^s`) on codewords hitting heavy blocks on `≥ 0.9 n` indices.
* `Papers.arxiv_2504_19470.LLPY.llpy_query_weight_tail`: simultaneous Case-A (McDiarmid) + Case-B
  (FRS list recovery) high-probability bound over random `H` uniformly over all `2^sLen` classical
  witnesses.
* `Papers.arxiv_2504_19470.LLPY.llpy_lemma52_item2`: **Lemma 5.2, Item 2** (`[LLPY24]` Lemma 6.1).
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

/-! ### 1. Classical-Oracle BBBV Hybrid Bound -/

/-- A classical phase oracle is real diagonal, so all four `OracleOpKind` variants agree. -/
theorem oracleOpKind_apply_classicalPhaseOracle (kind : OracleOpKind) (O : ClassicalOracle)
    (k : ℕ) : kind.apply (classicalPhaseOracle O k) = classicalPhaseOracle O k :=
  OracleOpKind.apply_classicalPhaseOracle kind O k

/-- Whether a single gate instruction `g` queries classical string `q` on basis state `x`. -/
@[expose] def gateQueriesAt {W : ℕ} (g : UnitaryOracleGateCode) (x : Fin W → Bool)
    (q : List Bool) : Prop :=
  match g with
  | .gate _ => False
  | .oracle _ none targets =>
    targets.Nodup ∧ (∀ i ∈ targets, i < W) ∧ targets.map (readBit x) = q
  | .oracle _ (some c) targets =>
    (c :: targets).Nodup ∧ (∀ i ∈ c :: targets, i < W) ∧
      readBit x c = true ∧ targets.map (readBit x) = q

instance instDecidableGateQueriesAt {W : ℕ} (g : UnitaryOracleGateCode) (x : Fin W → Bool)
    (q : List Bool) : Decidable (gateQueriesAt g x q) := by
  cases g with
  | gate _ => exact inferInstanceAs (Decidable False)
  | oracle _ ctrl targets =>
    cases ctrl <;> unfold gateQueriesAt <;> infer_instance

/-- Squared amplitude with which gate `g` queries `q` on state `ψ`. -/
noncomputable def stepQueryMass {W : ℕ} (g : UnitaryOracleGateCode) (ψ : Qubits W)
    (q : List Bool) : ℝ :=
  ∑ x : Fin W → Bool, if gateQueriesAt g x q then ‖ψ.ofLp x‖ ^ 2 else 0

theorem stepQueryMass_nonneg {W : ℕ} (g : UnitaryOracleGateCode) (ψ : Qubits W) (q : List Bool) :
    0 ≤ stepQueryMass g ψ q :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem stepQueryMass_sum_le {W : ℕ} (g : UnitaryOracleGateCode) (ψ : Qubits W)
    (S : Finset (List Bool)) :
    ∑ q ∈ S, stepQueryMass g ψ q ≤ ‖ψ‖ ^ 2 := by
  unfold stepQueryMass
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hex : ∃ q ∈ S, gateQueriesAt g x q
  · obtain ⟨q₀, hq₀S, hq₀⟩ := hex
    have huniq : ∀ q ∈ S, gateQueriesAt g x q → q = q₀ := by
      intro q _ hq
      cases g with
      | gate _ => exact hq.elim
      | oracle _ ctrl targets =>
        cases ctrl
        · exact hq.2.2.symm.trans hq₀.2.2
        · exact hq.2.2.2.symm.trans hq₀.2.2.2
    rw [Finset.sum_eq_single q₀]
    · simp [hq₀]
    · intro q hqS hne; rw [ite_eq_right fun h => hne (huniq q hqS h)]
    · intro h; exact absurd hq₀S h
  · push Not at hex
    rw [Finset.sum_eq_zero fun q hq => ite_eq_right (hex q hq)]
    positivity

/-- Single-step BBBV perturbation bound for two classical phase oracles `O₀, O₁`. -/
private theorem single_step_classical_hybrid_le {W : ℕ} (O₀ O₁ : ClassicalOracle)
    (g : UnitaryOracleGateCode) (ψ : Qubits W) {S : Finset (List Bool)}
    (hdiff : ∀ q, O₁ q ≠ O₀ q → q ∈ S) :
    ‖(ofOracleCodes W (classicalPhaseOracle O₁) [g]).eval ψ -
      (ofOracleCodes W (classicalPhaseOracle O₀) [g]).eval ψ‖ ≤
      if g.isOracle then 2 * Real.sqrt (∑ q ∈ S, stepQueryMass g ψ q) else 0 := by
  classical
  cases g with
  | gate c =>
    simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?_gate,
        UnitaryOracleGateCode.isOracle_gate,
      Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero, le_rfl]
  | oracle kind ctrl targets =>
    simp only [UnitaryOracleGateCode.isOracle_oracle,
      ↓reduceIte]
    have hact (O : ClassicalOracle) (x : Fin W → Bool) :
        ((ofOracleCodes W (classicalPhaseOracle O) [.oracle kind ctrl targets]).eval ψ).ofLp x =
          (if _ : match ctrl with
            | none => targets.Nodup ∧ ∀ i ∈ targets, i < W
            | some c => (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < W then
            if (match ctrl with | none => true | some c => readBit x c) &&
                O (targets.map (readBit x)) then (-1 : ℂ) else 1
          else 1) * ψ.ofLp x := by
      have hdiag {k : ℕ} (e : Fin k ↪ Fin W) (D : Gate k)
          (hD : ∀ y z : Fin k → Bool, (D : Matrix _ _ ℂ) y z =
            if y = z then (D : Matrix _ _ ℂ) z z else 0) :
          (PlacedGate.eval ⟨k, D, e⟩ ψ).ofLp x = (D : Matrix _ _ ℂ) (x ∘ e) (x ∘ e) * ψ.ofLp x := by
        conv_lhs => rw [← sum_smul_ket ψ]
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single x]
        · rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PlacedGate.eval_ket_apply,
            PlacedGate.matrix_apply, ite_eq_left (fun _ _ => rfl), mul_comm]
        · intro z _ hzx
          rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PlacedGate.eval_ket_apply,
            PlacedGate.matrix_apply]
          by_cases hAg : ∀ j, (¬∃ i, e i = j) → x j = z j
          · rw [ite_eq_left hAg]
            have hne : x ∘ e ≠ z ∘ e := by
              intro heq; apply hzx; funext j
              by_cases hj : ∃ i, e i = j
              · obtain ⟨i, rfl⟩ := hj; exact (congrFun heq i).symm
              · exact (hAg j hj).symm
            rw [hD, ite_eq_right hne, mul_zero]
          · rw [ite_eq_right hAg, mul_zero]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      cases ctrl with
      | none =>
        by_cases hwf : targets.Nodup ∧ ∀ i ∈ targets, i < W
        · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
              UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                dite_eq_left hwf,
                  Circuit.eval_cons,
            Circuit.eval_nil, oracleOpKind_apply_classicalPhaseOracle]
          rw [hdiag _ _ (fun y z => by
            by_cases h : y = z
            · subst h; simp
            · rw [classicalPhaseOracle_apply, ite_eq_right h, ite_eq_right h])]
          rw [classicalPhaseOracle_apply, ite_eq_left rfl]
          have hlist : List.ofFn (x ∘ UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2) =
              targets.map (readBit x) := by
            refine List.ext_getElem (by simp) fun j hj1 _ => ?_
            simp only [List.length_ofFn] at hj1
            simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_map,
              UnitaryOracleGateCode.wireEmb_apply]
            rw [readBit_of_lt _ (hwf.2 _ (List.getElem_mem hj1))]
          rw [hlist]
          simp only [Bool.true_and]
        · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
              UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                dite_eq_right hwf,
                  Circuit.eval_nil, one_mul]
      | some c =>
        by_cases hwf : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < W
        · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left hwf,
                  Circuit.eval_cons,
            Circuit.eval_nil, oracleOpKind_apply_classicalPhaseOracle]
          rw [hdiag _ _ (fun y z => by
            by_cases h : y = z
            · subst h; simp
            · rw [controlledGate_classicalPhaseOracle, ite_eq_right h, ite_eq_right h])]
          rw [controlledGate_classicalPhaseOracle, ite_eq_left rfl]
          have hc_lt : c < W := hwf.2 c List.mem_cons_self
          have h0 : (x ∘ UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2) 0 =
              readBit x c := by
            rw [readBit_of_lt _ hc_lt]; rfl
          have htail : List.ofFn
              (Fin.tail (x ∘ UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2)) =
              targets.map (readBit x) := by
            refine List.ext_getElem (by simp) fun j hj1 _ => ?_
            simp only [List.length_ofFn] at hj1
            simp only [List.getElem_ofFn, Fin.tail, Function.comp_apply, List.getElem_map]
            rw [readBit_of_lt _ (hwf.2 _ (List.mem_cons_of_mem _ (List.getElem_mem hj1)))]
            rfl
          rw [h0, htail]
        · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_right hwf,
                  Circuit.eval_nil, one_mul]
    -- Compute the squared norm of the difference vector!
    have hsq : ‖(ofOracleCodes W (classicalPhaseOracle O₁) [.oracle kind ctrl targets]).eval ψ -
        (ofOracleCodes W (classicalPhaseOracle O₀) [.oracle kind ctrl targets]).eval ψ‖ ^ 2 ≤
        4 * ∑ q ∈ S, stepQueryMass (.oracle kind ctrl targets) ψ q := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (x : Fin W → Bool) :
          ‖((ofOracleCodes W (classicalPhaseOracle O₁) [.oracle kind ctrl targets]).eval ψ -
            (ofOracleCodes W (classicalPhaseOracle O₀) [.oracle kind ctrl targets]).eval ψ).ofLp
              x‖ ^ 2 ≤
            4 * ∑ q ∈ S, if gateQueriesAt (.oracle kind ctrl targets) x q then ‖ψ.ofLp x‖ ^ 2
              else 0 := by
        rw [WithLp.ofLp_sub, Pi.sub_apply, hact O₁ x, hact O₀ x, ← sub_mul, norm_mul, mul_pow]
        set qx := targets.map (readBit x)
        by_cases hq_diff : O₁ qx ≠ O₀ qx
        · have hqxS : qx ∈ S := hdiff qx hq_diff
          cases ctrl with
          | none =>
            by_cases hwf : targets.Nodup ∧ ∀ i ∈ targets, i < W
            · have hgq : gateQueriesAt (.oracle kind none targets) x qx := ⟨hwf.1, hwf.2, rfl⟩
              have hsum_ge : ‖ψ.ofLp x‖ ^ 2 ≤
                  ∑ q ∈ S, if gateQueriesAt (.oracle kind none targets) x q then ‖ψ.ofLp x‖ ^ 2
                    else 0 := by
                have hmem := Finset.single_le_sum (f := fun q =>
                    if gateQueriesAt (.oracle kind none targets) x q then ‖ψ.ofLp x‖ ^ 2 else 0)
                  (fun _ _ => by split_ifs <;> positivity) hqxS
                simpa [hgq] using hmem
              have hphase : ‖(if O₁ qx = true then (-1 : ℂ) else 1) -
                  (if O₀ qx = true then (-1 : ℂ) else 1)‖ ^ 2 ≤ 4 := by
                cases O₁ qx <;> cases O₀ qx <;> norm_num
              simp only [dite_eq_left hwf, Bool.true_and]
              nlinarith [sq_nonneg ‖ψ.ofLp x‖]
            · simp only [dite_eq_right hwf, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
              exact mul_nonneg (by norm_num)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          | some c =>
            by_cases hwf : (c :: targets).Nodup ∧ ∀ i ∈ c :: targets, i < W
            · cases hc : readBit x c
              · simp only [dite_eq_left hwf, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
                exact mul_nonneg (by norm_num)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              · have hgq : gateQueriesAt (.oracle kind (some c) targets) x qx :=
                  ⟨hwf.1, hwf.2, hc, rfl⟩
                have hsum_ge : ‖ψ.ofLp x‖ ^ 2 ≤
                    ∑ q ∈ S, if gateQueriesAt (.oracle kind (some c) targets) x q then
                      ‖ψ.ofLp x‖ ^ 2 else 0 := by
                  have hmem := Finset.single_le_sum (f := fun q =>
                      if gateQueriesAt (.oracle kind (some c) targets) x q then ‖ψ.ofLp x‖ ^ 2
                        else 0)
                    (fun _ _ => by split_ifs <;> positivity) hqxS
                  simpa [hgq] using hmem
                have hphase : ‖(if O₁ qx = true then (-1 : ℂ) else 1) -
                    (if O₀ qx = true then (-1 : ℂ) else 1)‖ ^ 2 ≤ 4 := by
                  cases O₁ qx <;> cases O₀ qx <;> norm_num
                simp only [dite_eq_left hwf, hc, Bool.true_and]
                nlinarith [sq_nonneg ‖ψ.ofLp x‖]
            · simp only [dite_eq_right hwf, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
              exact mul_nonneg (by norm_num)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        · push Not at hq_diff
          simp only [hq_diff, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
          exact mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      calc _ ≤ ∑ x : Fin W → Bool, 4 * ∑ q ∈ S,
              if gateQueriesAt (.oracle kind ctrl targets) x q then ‖ψ.ofLp x‖ ^ 2 else 0 :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = 4 * ∑ q ∈ S, stepQueryMass (.oracle kind ctrl targets) ψ q := by
            rw [← Finset.mul_sum, Finset.sum_comm]; rfl
    have hnn : 0 ≤ ∑ q ∈ S, stepQueryMass (.oracle kind ctrl targets) ψ q :=
      Finset.sum_nonneg fun _ _ => stepQueryMass_nonneg _ _ _
    calc _ = Real.sqrt (‖(ofOracleCodes W (classicalPhaseOracle O₁)
              [.oracle kind ctrl targets]).eval ψ -
            (ofOracleCodes W (classicalPhaseOracle O₀)
              [.oracle kind ctrl targets]).eval ψ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (4 * ∑ q ∈ S, stepQueryMass (.oracle kind ctrl targets) ψ q) :=
          Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (∑ q ∈ S, stepQueryMass (.oracle kind ctrl targets) ψ q) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Total squared query weight on `q` across all oracle gates of `gs` against oracle `O₀`. -/
noncomputable def classicalQueryWeight (W : ℕ) (O₀ : ClassicalOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (q : List Bool) : ℝ :=
  ∑ k : Fin gs.length,
    stepQueryMass gs[k.1] ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q

theorem classicalQueryWeight_nonneg (W : ℕ) (O₀ : ClassicalOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (q : List Bool) :
    0 ≤ classicalQueryWeight W O₀ gs Φ₀ q :=
  Finset.sum_nonneg fun _ _ => stepQueryMass_nonneg _ _ _

private theorem card_filter_isOracle_eq_countP (gs : List UnitaryOracleGateCode) :
    (Finset.univ.filter fun k : Fin gs.length => gs[k.1].isOracle = true).card =
      gs.countP UnitaryOracleGateCode.isOracle := by
  rw [Finset.card_filter]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, ← ih]
    change (∑ k : Fin (gs.length + 1), if (g :: gs)[k.1].isOracle = true then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    exact Nat.add_comm _ _

private theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem classicalQueryWeight_sum_le (W : ℕ) (O₀ : ClassicalOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (hΦ₀ : ‖Φ₀‖ = 1) (S : Finset (List Bool)) :
    ∑ q ∈ S, classicalQueryWeight W O₀ gs Φ₀ q ≤ (oracleQueryCount gs : ℝ) := by
  unfold classicalQueryWeight
  rw [Finset.sum_comm]
  have hterm (k : Fin gs.length) :
      (∑ q ∈ S, stepQueryMass gs[k.1]
        ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q) ≤
        if gs[k.1].isOracle then (1 : ℝ) else 0 := by
    cases hg : gs[k.1] with
    | gate c =>
      simp [stepQueryMass, gateQueriesAt, UnitaryOracleGateCode.isOracle_gate]
    | oracle kind ctrl targets =>
      simp only [UnitaryOracleGateCode.isOracle_oracle,
        ↓reduceIte]
      have h1 := stepQueryMass_sum_le (.oracle kind ctrl targets)
        ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) S
      rwa [LinearIsometryEquiv.norm_map, hΦ₀, one_pow] at h1
  calc _ ≤ ∑ k : Fin gs.length, if gs[k.1].isOracle then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((Finset.univ.filter fun k : Fin gs.length => gs[k.1].isOracle = true).card : ℝ) := by
        simp
    _ = (oracleQueryCount gs : ℝ) := by
        exact_mod_cast card_filter_isOracle_eq_countP gs

/-- **Classical-Oracle BBBV Hybrid Theorem**: if `O₁` and `O₀` differ only on queries in `S`, then
`‖U_{O₁} Φ₀ - U_{O₀} Φ₀‖ ≤ 2 √(T · ∑_{q ∈ S} classicalQueryWeight W O₀ gs Φ₀ q)`. -/
theorem norm_eval_classicalPhaseOracle_sub_le {W : ℕ} (O₀ O₁ : ClassicalOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) {S : Finset (List Bool)}
    (hdiff : ∀ q, O₁ q ≠ O₀ q → q ∈ S) :
    ‖(ofOracleCodes W (classicalPhaseOracle O₁) gs).eval Φ₀ -
      (ofOracleCodes W (classicalPhaseOracle O₀) gs).eval Φ₀‖ ≤
      2 * Real.sqrt ((oracleQueryCount gs : ℝ) *
        ∑ q ∈ S, classicalQueryWeight W O₀ gs Φ₀ q) := by
  -- Step 1: telescoping sum of single-step norms over `k : Fin gs.length`.
  have htel : ‖(ofOracleCodes W (classicalPhaseOracle O₁) gs).eval Φ₀ -
      (ofOracleCodes W (classicalPhaseOracle O₀) gs).eval Φ₀‖ ≤
      ∑ k : Fin gs.length,
        if gs[k.1].isOracle then
          2 * Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
            ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q)
        else 0 := by
    induction gs using List.reverseRecOn with
    | nil => simp [ofOracleCodes_eq_filterMap]
    | append_singleton gs g ih =>
      rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append]
      set ψ₁ := (ofOracleCodes W (classicalPhaseOracle O₁) gs).eval Φ₀
      set ψ₀ := (ofOracleCodes W (classicalPhaseOracle O₀) gs).eval Φ₀
      set U₁ := (ofOracleCodes W (classicalPhaseOracle O₁) [g]).eval
      set U₀ := (ofOracleCodes W (classicalPhaseOracle O₀) [g]).eval
      have htri : ‖U₁ ψ₁ - U₀ ψ₀‖ ≤ ‖ψ₁ - ψ₀‖ + ‖U₁ ψ₀ - U₀ ψ₀‖ := by
        calc ‖U₁ ψ₁ - U₀ ψ₀‖ = ‖U₁ (ψ₁ - ψ₀) + (U₁ ψ₀ - U₀ ψ₀)‖ := by
              rw [map_sub]; abel_nf
          _ ≤ ‖U₁ (ψ₁ - ψ₀)‖ + ‖U₁ ψ₀ - U₀ ψ₀‖ := norm_add_le _ _
          _ = ‖ψ₁ - ψ₀‖ + ‖U₁ ψ₀ - U₀ ψ₀‖ := by rw [LinearIsometryEquiv.norm_map]
      have hlast := single_step_classical_hybrid_le O₀ O₁ g ψ₀ hdiff
      have hsum_split : (∑ k : Fin (gs ++ [g]).length,
          if (gs ++ [g])[k.1].isOracle then
            2 * Real.sqrt (∑ q ∈ S, stepQueryMass (gs ++ [g])[k.1]
              ((ofOracleCodes W (classicalPhaseOracle O₀) ((gs ++ [g]).take k.1)).eval Φ₀) q)
          else 0) =
          (∑ k : Fin gs.length,
            if gs[k.1].isOracle then
              2 * Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
                ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q)
            else 0) +
          (if g.isOracle then 2 * Real.sqrt (∑ q ∈ S, stepQueryMass g ψ₀ q) else 0) := by
        let e : Fin (gs.length + 1) ≃ Fin (gs ++ [g]).length := finCongr (by simp)
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hg_eq : (gs ++ [g])[(e k.castSucc).1] = gs[k.1] := by
            simp [e, List.getElem_append_left k.2]
          have htake : (gs ++ [g]).take (e k.castSucc).1 = gs.take k.1 := by
            simp [e, List.take_append_of_le_length k.2.le]
          simp only [hg_eq, htake]
        · have hg_eq : (gs ++ [g])[(e (Fin.last gs.length)).1] = g := by
            simp [e]
          have htake : (gs ++ [g]).take (e (Fin.last gs.length)).1 = gs := by
            simp [e]
          simp only [hg_eq, htake, ψ₀]
      rw [hsum_split]
      exact htri.trans (add_le_add ih hlast)
  -- Step 2: Cauchy–Schwarz over the `oracleQueryCount gs` oracle steps!
  set I := Finset.univ.filter fun k : Fin gs.length => gs[k.1].isOracle = true
  have hI_card : I.card = oracleQueryCount gs := card_filter_isOracle_eq_countP gs
  have hcs_sq : (∑ k ∈ I, Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
        ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q)) ^ 2 ≤
      (I.card : ℝ) * ∑ k ∈ I, ∑ q ∈ S, stepQueryMass gs[k.1]
        ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q := by
    have h1 := sq_sum_le_card_mul_sum_sq_real I (fun k : Fin gs.length =>
      Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
        ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q))
    refine h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => stepQueryMass_nonneg _ _ _)
  have hsum_le : (∑ k ∈ I, ∑ q ∈ S, stepQueryMass gs[k.1]
      ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q) ≤
      ∑ q ∈ S, classicalQueryWeight W O₀ gs Φ₀ q := by
    unfold classicalQueryWeight
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_univ_sum_of_nonneg fun _ =>
      stepQueryMass_nonneg _ _ _
  have hrhs : (∑ k : Fin gs.length,
      if gs[k.1].isOracle then
        2 * Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
          ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q)
      else 0) =
      2 * ∑ k ∈ I, Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
        ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine htel.trans ?_
  rw [hrhs, ← hI_card]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc _ = Real.sqrt ((∑ k ∈ I, Real.sqrt (∑ q ∈ S, stepQueryMass gs[k.1]
              ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q)) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).symm
    _ ≤ Real.sqrt ((I.card : ℝ) * ∑ k ∈ I, ∑ q ∈ S, stepQueryMass gs[k.1]
          ((ofOracleCodes W (classicalPhaseOracle O₀) (gs.take k.1)).eval Φ₀) q) :=
        Real.sqrt_le_sqrt hcs_sq
    _ ≤ Real.sqrt ((I.card : ℝ) * ∑ q ∈ S, classicalQueryWeight W O₀ gs Φ₀ q) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))

/-- Level-`n` query weight on `v : Fin (llpyWordBits n) → Bool` against base oracle `O₀`. -/
noncomputable def llpyQueryWeight (W : ℕ) (O₀ : ClassicalOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (n : ℕ)
    (v : Fin (llpyWordBits n) → Bool) : ℝ :=
  classicalQueryWeight W O₀ gs Φ₀ (type1Query n (List.ofFn v))

theorem llpyQueryWeight_nonneg (W : ℕ) (O₀ : ClassicalOracle) (gs : List UnitaryOracleGateCode)
    (Φ₀ : Qubits W) (n : ℕ) (v : Fin (llpyWordBits n) → Bool) :
    0 ≤ llpyQueryWeight W O₀ gs Φ₀ n v :=
  classicalQueryWeight_nonneg _ _ _ _ _

theorem type1Query_ofFn_injective (n : ℕ) :
    Function.Injective (fun v : Fin (llpyWordBits n) → Bool => type1Query n (List.ofFn v)) := by
  intro v₁ v₂ h
  have h1 : parseUnaryStrict (List.replicate n true ++ false :: List.ofFn v₁) =
      parseUnaryStrict (List.replicate n true ++ false :: List.ofFn v₂) :=
    congrArg parseUnaryStrict (List.cons.inj h).2
  rw [parseUnaryStrict_replicate, parseUnaryStrict_replicate] at h1
  have h2 : List.ofFn v₁ = List.ofFn v₂ := (Prod.mk.inj (Option.some.inj h1)).2
  exact List.ofFn_injective h2

theorem sum_llpyQueryWeight_le (W : ℕ) (O₀ : ClassicalOracle) (gs : List UnitaryOracleGateCode)
    (Φ₀ : Qubits W) (hΦ₀ : ‖Φ₀‖ = 1) (n : ℕ) :
    ∑ v : Fin (llpyWordBits n) → Bool, llpyQueryWeight W O₀ gs Φ₀ n v ≤
      (oracleQueryCount gs : ℝ) := by
  set S := (Finset.univ : Finset (Fin (llpyWordBits n) → Bool)).image
    fun v => type1Query n (List.ofFn v)
  have heq : ∑ q ∈ S, classicalQueryWeight W O₀ gs Φ₀ q =
      ∑ v : Fin (llpyWordBits n) → Bool, llpyQueryWeight W O₀ gs Φ₀ n v :=
    Finset.sum_image fun _ _ _ _ h => type1Query_ofFn_injective n h
  rw [← heq]
  exact classicalQueryWeight_sum_le W O₀ gs Φ₀ hΦ₀ S

/-- Acceptance-probability difference bound for any pair of classical oracles differing only on
`{type1Query n (List.ofFn v) | llpyRelation n H v r}`. -/
theorem abs_measureProb_sub_le_sqrt_llpyQueryWeight {W : ℕ} (O₀ O₁ : ClassicalOracle)
    (gs : List UnitaryOracleGateCode) (Φ₀ : Qubits W) (hΦ₀ : ‖Φ₀‖ = 1)
    {n : ℕ} (H : llpyHashType n) (r : Fin n → Bool)
    (hdiff : ∀ q, O₁ q ≠ O₀ q →
      ∃ v : Fin (llpyWordBits n) → Bool, llpyRelation n H v r ∧ q = type1Query n (List.ofFn v)) :
    |measureProb ((ofOracleCodes W (classicalPhaseOracle O₁) gs).eval Φ₀) (accepting W) -
      measureProb ((ofOracleCodes W (classicalPhaseOracle O₀) gs).eval Φ₀) (accepting W)| ≤
      4 * Real.sqrt ((oracleQueryCount gs : ℝ) *
        ∑ v : Fin (llpyWordBits n) → Bool,
          @ite _ (llpyRelation n H v r) (Classical.propDecidable _)
            (llpyQueryWeight W O₀ gs Φ₀ n v) 0) := by
  classical
  set Vset := Finset.univ.filter fun v : Fin (llpyWordBits n) → Bool => llpyRelation n H v r
  set S := Vset.image fun v => type1Query n (List.ofFn v)
  have hS : ∀ q, O₁ q ≠ O₀ q → q ∈ S := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := hdiff q hq
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hsum_eq : ∑ q ∈ S, classicalQueryWeight W O₀ gs Φ₀ q =
      ∑ v : Fin (llpyWordBits n) → Bool,
        if llpyRelation n H v r then llpyQueryWeight W O₀ gs Φ₀ n v else 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => type1Query_ofFn_injective n h), ← Finset.sum_filter]
    rfl
  have hnorm1 : ‖(ofOracleCodes W (classicalPhaseOracle O₁) gs).eval Φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hΦ₀]
  have hnorm0 : ‖(ofOracleCodes W (classicalPhaseOracle O₀) gs).eval Φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hΦ₀]
  have hmp := abs_measureProb_sub_le hnorm1 hnorm0 (accepting W)
  have hhyb := norm_eval_classicalPhaseOracle_sub_le O₀ O₁ gs Φ₀ hS
  rw [hsum_eq] at hhyb
  linarith

/-! ### 2. Case B: Folded Reed–Solomon List-Recovery Cardinality Bound -/

/-- Auxiliary ratio inequality for `Nat.choose` via descending factorials. -/
private theorem pow_mul_choose_le_pow_mul_choose {a b k : ℕ}
    (hstep : ∀ j < k, 21 * (b + 1 + j) ≤ 20 * (a + 1 + j)) :
    21 ^ k * Nat.choose (b + k) k ≤ 20 ^ k * Nat.choose (a + k) k := by
  have hdesc : ∀ m : ℕ, (∀ j < m, 21 * (b + 1 + j) ≤ 20 * (a + 1 + j)) →
      21 ^ m * (b + m).descFactorial m ≤ 20 ^ m * (a + m).descFactorial m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih fun j hj => hm j (Nat.lt_succ_of_lt hj)
      have h2 := hm m (Nat.lt_succ_self m)
      have hd (x : ℕ) : (x + (m + 1)).descFactorial (m + 1) =
          (x + 1 + m) * (x + m).descFactorial m := by
        rw [show x + (m + 1) = (x + m) + 1 by omega, Nat.succ_descFactorial_succ,
          show x + m + 1 = x + 1 + m by omega]
      rw [hd b, hd a, pow_succ', pow_succ']
      calc 21 * 21 ^ m * ((b + 1 + m) * (b + m).descFactorial m)
          = (21 * (b + 1 + m)) * (21 ^ m * (b + m).descFactorial m) := by ring
        _ ≤ (20 * (a + 1 + m)) * (20 ^ m * (a + m).descFactorial m) :=
            Nat.mul_le_mul h2 h1
        _ = 20 * 20 ^ m * ((a + 1 + m) * (a + m).descFactorial m) := by ring
  have hmain := hdesc k hstep
  have hfac (x : ℕ) : (x + k).descFactorial k = Nat.choose (x + k) k * k.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [hfac b, hfac a, ← mul_assoc, ← mul_assoc] at hmain
  exact Nat.le_of_mul_le_mul_right hmain (Nat.factorial_pos k)

/-- **Case B combinatorial bound**: for `n ≥ 100`, list size `ℓ ≥ 1`, and
`s = 16 * (Nat.clog 2 ℓ + 4)` with `20 * s ≤ llpyM n`, at most `(llpyQ n) ^ s` primal codewords
hit `S i` on at least `⌈0.9 n⌉` blocks. -/
theorem card_heavy_primal_codewords_le {n ℓ : ℕ} [DecidablePred (· ∈ primalBitCode n)]
    (hn : 100 ≤ n) (hℓ : 1 ≤ ℓ)
    (S : Fin n → Finset (Fin (llpyBlockBits n) → Bool)) (hS : ∀ i, (S i).card ≤ ℓ)
    (hsm20 : 20 * (16 * (Nat.clog 2 ℓ + 4)) ≤ llpyM n) :
    let tAgree := (9 * n + 9) / 10
    let s := 16 * (Nat.clog 2 ℓ + 4)
    (Finset.univ.filter fun v : Fin (llpyWordBits n) → Bool =>
      z2VecOfBool n v ∈ primalBitCode n ∧
      tAgree ≤ (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card).card ≤
      (llpyQ n) ^ s := by
  classical
  intro tAgree s
  have hn1 : 1 ≤ n := by omega
  have hKb := llpyK_bounds hn1
  have hm12 := llpyM_ge n
  have hqB := llpyQ_bounds n
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hsm : s ≤ llpyM n := by omega
  have ht1 : 1 ≤ tAgree := by dsimp only [tAgree]; omega
  let r := 64 * s
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hcardF : Fintype.card (llpyField n) = llpyQ n := card_llpyField n
  have hord : orderOf (llpyGen n) = Fintype.card (llpyField n) - 1 := by
    rw [hcardF]; exact orderOf_llpyGen n
  have hmN_le : llpyM n * n ≤ Fintype.card (llpyField n) - 1 := by
    rw [hcardF]; exact (llpyM_mul_n_lt_llpyQ_sub_one n).le
  -- Check `hD_le : r * tAgree * (m - s + 1) ≤ K * q`.
  have ht_le_n : tAgree ≤ n := by dsimp only [tAgree]; omega
  have hK5 : 4 * (llpyM n * n) ≤ 5 * llpyK n := by simp only [llpyK_eq]; omega
  have hD_le : r * tAgree * (llpyM n - s + 1) ≤ llpyK n * Fintype.card (llpyField n) := by
    rw [hcardF]
    have h1 : r * tAgree * (llpyM n - s + 1) ≤ 64 * s * (llpyM n * n) := by
      have hm1 : llpyM n - s + 1 ≤ llpyM n := by omega
      have htn : tAgree * (llpyM n - s + 1) ≤ n * llpyM n := Nat.mul_le_mul ht_le_n hm1
      calc r * tAgree * (llpyM n - s + 1)
          = 64 * s * (tAgree * (llpyM n - s + 1)) := by dsimp only [r]; ring
        _ ≤ 64 * s * (n * llpyM n) := Nat.mul_le_mul_left _ htn
        _ = 64 * s * (llpyM n * n) := by ring
    have h2 : 5 * (r * tAgree * (llpyM n - s + 1)) ≤ 5 * (80 * s * llpyK n) := by nlinarith
    have h3 : r * tAgree * (llpyM n - s + 1) ≤ 80 * s * llpyK n := by omega
    have hm_le : llpyM n ≤ n + 12 := by
      simp only [llpyM_eq]; have := Nat.div_le_self n (llpyT n); omega
    have hs_le : s ≤ n + 3 := by omega
    have h80 : 80 * s ≤ llpyQ n := by nlinarith
    calc r * tAgree * (llpyM n - s + 1)
        ≤ 80 * s * llpyK n := h3
      _ ≤ llpyQ n * llpyK n := Nat.mul_le_mul_right _ h80
      _ = llpyK n * llpyQ n := mul_comm _ _
  -- Check `hcount`: `16 * u ≥ 17 * r` gives `(21/20)^(s+1) > 16 * ℓ`.
  set u := r * tAgree * (llpyM n - s + 1) / llpyK n
  have hu_ge : 17 * r ≤ 16 * u := by
    have h5K : 5 * llpyK n ≤ 4 * (llpyM n * n) + 4 := by simp only [llpyK_eq]; omega
    have hmn_ge : 1200 ≤ llpyM n * n := by nlinarith
    have h1000K : 1000 * llpyK n ≤ 801 * (llpyM n * n) := by nlinarith
    have ht10 : 9 * n ≤ 10 * tAgree := by dsimp only [tAgree]; omega
    have hm20 : 19 * llpyM n ≤ 20 * (llpyM n - s + 1) := by omega
    have hprod_ge : 171 * (llpyM n * n) ≤ 200 * (tAgree * (llpyM n - s + 1)) := by
      have : (9 * n) * (19 * llpyM n) ≤ (10 * tAgree) * (20 * (llpyM n - s + 1)) :=
        Nat.mul_le_mul ht10 hm20
      linarith
    have hnum : (17 * r + 16) * llpyK n ≤ 16 * (r * tAgree * (llpyM n - s + 1)) := by
      have hA : 1000 * ((17 * r + 16) * llpyK n) ≤ (17 * r + 16) * (801 * (llpyM n * n)) := by
        calc 1000 * ((17 * r + 16) * llpyK n)
            = (17 * r + 16) * (1000 * llpyK n) := by ring
          _ ≤ (17 * r + 16) * (801 * (llpyM n * n)) := Nat.mul_le_mul_left _ h1000K
      have hB : 1000 * (16 * (r * tAgree * (llpyM n - s + 1))) ≥
          80 * r * (171 * (llpyM n * n)) := by
        have := Nat.mul_le_mul_left (80 * r) hprod_ge
        calc 80 * r * (171 * (llpyM n * n))
            ≤ 80 * r * (200 * (tAgree * (llpyM n - s + 1))) := this
          _ = 1000 * (16 * (r * tAgree * (llpyM n - s + 1))) := by ring
      have hr_ge : 4096 ≤ r := by
        have hs64 : 64 ≤ s := by dsimp only [s]; omega
        dsimp only [r]; omega
      have hcmp : (17 * r + 16) * 801 ≤ 80 * r * 171 := by linarith
      have hC : (17 * r + 16) * (801 * (llpyM n * n)) ≤ 80 * r * (171 * (llpyM n * n)) := by
        calc (17 * r + 16) * (801 * (llpyM n * n))
            = ((17 * r + 16) * 801) * (llpyM n * n) := by ring
          _ ≤ (80 * r * 171) * (llpyM n * n) := Nat.mul_le_mul_right _ hcmp
          _ = 80 * r * (171 * (llpyM n * n)) := by ring
      have hfin : 1000 * ((17 * r + 16) * llpyK n) ≤
          1000 * (16 * (r * tAgree * (llpyM n - s + 1))) := hA.trans (hC.trans hB)
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    have hdiv := Nat.div_add_mod (r * tAgree * (llpyM n - s + 1)) (llpyK n)
    have hmod := Nat.mod_lt (r * tAgree * (llpyM n - s + 1)) hKb.1
    have hle1 : (17 * r + 16) * llpyK n ≤ 16 * (llpyK n * u + llpyK n) := by
      have hsub : r * tAgree * (llpyM n - s + 1) ≤ llpyK n * u + llpyK n := by
        dsimp only [u]; omega
      exact hnum.trans (Nat.mul_le_mul_left 16 hsub)
    have hle2 : 17 * r * llpyK n + 16 * llpyK n ≤ 16 * u * llpyK n + 16 * llpyK n := by
      calc 17 * r * llpyK n + 16 * llpyK n = (17 * r + 16) * llpyK n := by ring
        _ ≤ 16 * (llpyK n * u + llpyK n) := hle1
        _ = 16 * u * llpyK n + 16 * llpyK n := by ring
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right hle2) hKb.1
  have hchoose_ratio :
      21 ^ (s + 1) * Nat.choose (r + s) (s + 1) ≤ 20 ^ (s + 1) * Nat.choose (u + s) (s + 1) := by
    have h1 := pow_mul_choose_le_pow_mul_choose (a := u - 1) (b := r - 1) (k := s + 1)
      (fun j hj => by
        have hr_ge : 64 * s = r := rfl
        have hs64 : 64 ≤ s := by dsimp only [s]; omega
        omega)
    have hr1' : r - 1 + (s + 1) = r + s := by omega
    have hu1' : u - 1 + (s + 1) = u + s := by omega
    rwa [hr1', hu1'] at h1
  have hpow21 : 16 * ℓ * 20 ^ (s + 1) ≤ 21 ^ (s + 1) := by
    have hbase : 2 * 20 ^ 16 ≤ 21 ^ 16 := by norm_num
    set e := Nat.clog 2 ℓ + 4
    have hpow_e : 2 ^ e * 20 ^ (16 * e) ≤ 21 ^ (16 * e) := by
      calc 2 ^ e * 20 ^ (16 * e)
          = (2 * 20 ^ 16) ^ e := by rw [mul_pow, ← pow_mul]
        _ ≤ (21 ^ 16) ^ e := Nat.pow_le_pow_left hbase e
        _ = 21 ^ (16 * e) := by rw [← pow_mul]
    have h2e : 16 * ℓ ≤ 2 ^ e := by
      dsimp only [e]
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num, mul_comm _ 16]
      exact Nat.mul_le_mul_left 16 (Nat.le_pow_clog (by norm_num) ℓ)
    have hstep1 : 16 * ℓ * 20 ^ s ≤ 21 ^ s := by
      calc 16 * ℓ * 20 ^ s ≤ 2 ^ e * 20 ^ (16 * e) := Nat.mul_le_mul_right _ h2e
        _ ≤ 21 ^ s := hpow_e
    calc 16 * ℓ * 20 ^ (s + 1)
        = (16 * ℓ * 20 ^ s) * 20 := by rw [pow_succ]; ring
      _ ≤ 21 ^ s * 21 := Nat.mul_le_mul hstep1 (by omega)
      _ = 21 ^ (s + 1) := by rw [pow_succ]
  have hcount : n * ℓ * (llpyM n - s + 1) * Nat.choose (r + s) (s + 1) <
      llpyK n * Nat.choose (u + s) (s + 1) := by
    have hnmK : n * (llpyM n - s + 1) ≤ 2 * llpyK n := by
      have hm1 : llpyM n - s + 1 ≤ llpyM n := by omega
      have hmul1 : n * (llpyM n - s + 1) ≤ llpyM n * n :=
        (Nat.mul_le_mul_left n hm1).trans_eq (mul_comm _ _)
      omega
    have hch_pos : 0 < Nat.choose (r + s) (s + 1) := Nat.choose_pos (by dsimp only [r]; omega)
    have h20_pos : 0 < 20 ^ (s + 1) := by positivity
    have hmul : (n * ℓ * (llpyM n - s + 1) * Nat.choose (r + s) (s + 1)) * 20 ^ (s + 1) <
        (llpyK n * Nat.choose (u + s) (s + 1)) * 20 ^ (s + 1) := by
      calc (n * ℓ * (llpyM n - s + 1) * Nat.choose (r + s) (s + 1)) * 20 ^ (s + 1)
          = (n * (llpyM n - s + 1)) * (ℓ * 20 ^ (s + 1) * Nat.choose (r + s) (s + 1)) := by ring
        _ ≤ (2 * llpyK n) * (ℓ * 20 ^ (s + 1) * Nat.choose (r + s) (s + 1)) :=
            Nat.mul_le_mul_right _ hnmK
        _ < (16 * llpyK n) * (ℓ * 20 ^ (s + 1) * Nat.choose (r + s) (s + 1)) := by
            have hKpos : 0 < llpyK n := hKb.1
            have hpos : 0 < ℓ * 20 ^ (s + 1) * Nat.choose (r + s) (s + 1) := by positivity
            exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = llpyK n * ((16 * ℓ * 20 ^ (s + 1)) * Nat.choose (r + s) (s + 1)) := by ring
        _ ≤ llpyK n * (21 ^ (s + 1) * Nat.choose (r + s) (s + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow21)
        _ ≤ llpyK n * (20 ^ (s + 1) * Nat.choose (u + s) (s + 1)) :=
            Nat.mul_le_mul_left _ hchoose_ratio
        _ = (llpyK n * Nat.choose (u + s) (s + 1)) * 20 ^ (s + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Transfer `S` from bit-blocks to field-blocks via `blockFieldOfBits n (llpyPowerBasis n)`!
  let S_F : Fin n → Finset (Fin (llpyM n) → llpyField n) := fun i =>
    (S i).image (blockFieldOfBits n (llpyPowerBasis n))
  have hSF_card : ∀ i, (S_F i).card ≤ ℓ := fun i =>
    Finset.card_image_le.trans (hS i)
  have hLR := FoldedRS.card_frsListRecovery_le (llpyGen n) (llpyM n) n (llpyK n) s r ℓ tAgree
    hord hs1 hsm hKb.1 hKb.2.1.le hmN_le hr1 ht1 S_F hSF_card hD_le hcount
  rw [hcardF] at hLR
  -- Map each heavy primal bit-codeword injectively into the FRS list-recovery set of polynomials!
  set Vheavy := Finset.univ.filter fun v : Fin (llpyWordBits n) → Bool =>
    z2VecOfBool n v ∈ primalBitCode n ∧
    tAgree ≤ (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card
  set Fset : Set (Polynomial.degreeLT (llpyField n) (llpyK n)) :=
    {f | tAgree ≤ (Finset.univ.filter fun i : Fin n =>
      (fun j : Fin (llpyM n) => f.1.eval (llpyGen n ^ (i.1 * llpyM n + j.1))) ∈ S_F i).card}
  have hmap : ∀ v : ↥Vheavy, ∃ f : ↥Fset,
      z2VecOfBool n v.1 =
        bitExpand n (llpyPowerBasis n)
          (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f.1.1) := by
    rintro ⟨v, hv⟩
    obtain ⟨hv_code, hv_ag⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨x, hx_frs, hx_eq⟩ := mem_primalBitCode.mp hv_code
    obtain ⟨f, hf_deg, hf_eval⟩ := InformationTheory.mem_frsCode.mp hx_frs
    have hx_enc : x = InformationTheory.frsEncode (llpyGen n) (llpyM n) n f := by
      funext i j; rw [InformationTheory.frsEncode_apply]; exact (hf_eval i j).symm
    refine ⟨⟨⟨f, hf_deg⟩, ?_⟩, hx_eq.symm.trans (congrArg _ hx_enc)⟩
    have hsub : (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i) ⊆
        (Finset.univ.filter fun i : Fin n =>
          (fun j : Fin (llpyM n) => f.eval (llpyGen n ^ (i.1 * llpyM n + j.1))) ∈ S_F i) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨llpyBlockOfWord n v i, hi.2, ?_⟩⟩
      rw [← bitExpand_symm_eq_blockFieldOfBits, ← hx_eq, LinearEquiv.symm_apply_apply]
      funext j; exact (hf_eval i j).symm
    exact hv_ag.trans (Finset.card_le_card hsub)
  let φ : ↥Vheavy → ↥Fset := fun v => (hmap v).choose
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ heq
    have h1 := (hmap v₁).choose_spec
    have h2 := (hmap v₂).choose_spec
    have hfv : (φ v₁).1.1 = (φ v₂).1.1 := congrArg (fun u => u.1.1) heq
    apply Subtype.ext
    exact z2VecOfBool_injective n (h1.trans ((congrArg (fun g =>
      bitExpand n (llpyPowerBasis n) (InformationTheory.frsEncode (llpyGen n) (llpyM n) n g))
      hfv).trans h2.symm))
  have : Finite (Polynomial.degreeLT (llpyField n) (llpyK n)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv (llpyField n) (llpyK n)).symm.toEquiv
  rw [show Vheavy.card = Nat.card ↥Vheavy by simp]
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans hLR

/-! ### 3. Case A: McDiarmid Concentration on Light Blocks -/

/-- Uniform finite probability measure on `ι → Bool` has equal mass `(2 ^ card ι)⁻¹`. -/
private theorem pi_uniformBool_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    (Cslib.Probability.PMF.pi (fun _ : ι => PMF.uniformOfFintype Bool) x).toReal =
      ((Fintype.card (ι → Bool) : ℝ))⁻¹ := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  simp [PMF.uniformOfFintype_apply, Fintype.card_pi]

private theorem pi_uniformBool_toOuterMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.pi (fun _ : ι => PMF.uniformOfFintype Bool)).toOuterMeasure
        {x | P x}).toReal =
      ((Finset.univ.filter fun x : ι → Bool => P x).card : ℝ) /
        (Fintype.card (ι → Bool) : ℝ) := by
  let μ := Cslib.Probability.PMF.pi (fun _ : ι => PMF.uniformOfFintype Bool)
  have h1 : μ.toOuterMeasure {x | P x} = ∑ x ∈ Finset.univ.filter P, μ x := by
    rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P x <;> simp [Set.indicator, hx]
  rw [h1, ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x)]
  simp only [μ, pi_uniformBool_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private def llpyHashSplitEquiv {n : ℕ}
    (S : Fin n → Finset (Fin (llpyBlockBits n) → Bool)) :
    llpyHashType n ≃
      ({p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∈ S p.1} → Bool) ×
      ({p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∉ S p.1} → Bool) where
  toFun H := (fun p => H p.1.1 p.1.2, fun p => H p.1.1 p.1.2)
  invFun p i x := if h : x ∈ S i then p.1 ⟨(i, x), h⟩ else p.2 ⟨(i, x), h⟩
  left_inv H := by funext i x; by_cases h : x ∈ S i <;> simp [h]
  right_inv := fun ⟨hH, hL⟩ => by
    ext ⟨⟨i, x⟩, hx⟩
    · simp [hx]
    · simp [hx]

private theorem caseA_light_mean_le {n : ℕ}
    (S : Fin n → Finset (Fin (llpyBlockBits n) → Bool))
    (CA : Finset (Fin (llpyWordBits n) → Bool))
    (hCA_light : ∀ v ∈ CA,
      (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card < (9 * n + 9) / 10)
    (q : (Fin n → Bool) → (Fin (llpyWordBits n) → Bool) → ℝ)
    (hq_nn : ∀ r v, 0 ≤ q r v) {T : ℝ} (hq_sum : ∀ r, ∑ v, q r v ≤ T)
    (hH : {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∈ S p.1} → Bool) :
    let Light := {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∉ S p.1}
    ∑ hL : Light → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Light => PMF.uniformOfFintype Bool) hL).toReal *
          (((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v) ≤
      T * ((2 : ℝ)⁻¹) ^ (n / 10) := by
  intro Light
  simp_rw [pi_uniformBool_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hper_v (v : Fin (llpyWordBits n) → Bool) (hv : v ∈ CA) :
      ((Fintype.card (Light → Bool) : ℝ))⁻¹ *
        ∑ hL : Light → Bool, q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v ≤
        ((2 : ℝ)⁻¹) ^ (n / 10) * ∑ r : Fin n → Bool, q r v := by
    let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∉ S i
    have hJ_ge : n / 10 ≤ J.card := by
      have hvlt := hCA_light v hv
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i => llpyBlockOfWord n v i ∈ S i)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      dsimp only [J] at *
      omega
    have hfiber (r : Fin n → Bool) :
        ((Finset.univ.filter fun hL : Light → Bool =>
            llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v = r).card : ℝ) /
          (Fintype.card (Light → Bool) : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n / 10) := by
      let emb : ↥J → Light := fun i => ⟨(i.1, llpyBlockOfWord n v i.1),
        (Finset.mem_filter.mp i.2).2⟩
      have hemb_inj : Function.Injective emb := fun i₁ i₂ h =>
        Subtype.ext (congrArg (fun p : Light => p.1.1) h)
      let Jset : Finset Light := Finset.univ.image emb
      have hJset_card : Jset.card = J.card := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
      let rest := (Finset.univ : Finset Light) \ Jset
      have hcard_split : Fintype.card Light = J.card + rest.card := by
        rw [← hJset_card, ← Finset.card_univ]
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Jset)
        dsimp only [rest]; omega
      let proj : {hL : Light → Bool // llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v = r} →
          (↥rest → Bool) := fun hL p => hL.1 p.1
      have hproj_inj : Function.Injective proj := by
        rintro ⟨hL₁, h1⟩ ⟨hL₂, h2⟩ heq
        apply Subtype.ext; funext p
        by_cases hp : p ∈ Jset
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          have hi_not : llpyBlockOfWord n v i.1 ∉ S i.1 := (Finset.mem_filter.mp i.2).2
          have e1 : hL₁ (emb i) = r i.1 := by
            have := congrFun h1 i.1
            simpa [llpyFunc_apply, llpyHashSplitEquiv, hi_not, emb] using this
          have e2 : hL₂ (emb i) = r i.1 := by
            have := congrFun h2 i.1
            simpa [llpyFunc_apply, llpyHashSplitEquiv, hi_not, emb] using this
          exact e1.trans e2.symm
        · exact congrFun heq ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩
      have hcard_le : (Finset.univ.filter fun hL : Light → Bool =>
          llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v = r).card ≤ 2 ^ rest.card := by
        have h1 := Fintype.card_le_of_injective proj hproj_inj
        simp only [Fintype.card_subtype, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Finset.filter_mem_eq_inter, Finset.univ_inter] at h1
        exact h1
      have htot_card : Fintype.card (Light → Bool) = 2 ^ J.card * 2 ^ rest.card := by
        rw [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          hcard_split, pow_add]
      rw [htot_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ rest.card := by positivity
      calc ((Finset.univ.filter fun hL : Light → Bool =>
              llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v = r).card : ℝ) /
            ((2 : ℝ) ^ J.card * (2 : ℝ) ^ rest.card)
          ≤ (2 : ℝ) ^ rest.card / ((2 : ℝ) ^ J.card * (2 : ℝ) ^ rest.card) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ J.card := by
            rw [inv_pow]; field_simp [hpos.ne']
        _ ≤ ((2 : ℝ)⁻¹) ^ (n / 10) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hJ_ge
    have hgroup : (∑ hL : Light → Bool, q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v) =
        ∑ r : Fin n → Bool,
          ((Finset.univ.filter fun hL : Light → Bool =>
            llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v = r).card : ℝ) * q r v := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n → Bool)))
        (g := fun hL => llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_congr rfl fun hL hhL => by rw [(Finset.mem_filter.mp hhL).2]]
      simp only [Finset.sum_const, nsmul_eq_mul]
      congr 2
    rw [hgroup, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (hfiber r) (hq_nn r v)
  calc ((Fintype.card (Light → Bool) : ℝ))⁻¹ *
        (((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, ∑ hL : Light → Bool,
          q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v)
      = ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA,
          ((Fintype.card (Light → Bool) : ℝ))⁻¹ *
            ∑ hL : Light → Bool, q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v := by
        rw [mul_left_comm, Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, ((2 : ℝ)⁻¹) ^ (n / 10) * ∑ r : Fin n → Bool, q r v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => hper_v v hv) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (n / 10) *
          (((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool, ∑ v ∈ CA, q r v) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; ring
    _ ≤ ((2 : ℝ)⁻¹) ^ (n / 10) * (((2 : ℝ) ^ n)⁻¹ * ∑ _r : Fin n → Bool, T) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ => (Finset.sum_le_univ_sum_of_nonneg (hq_nn r)).trans
            (hq_sum r)) (by positivity)) (by positivity)
    _ = T * ((2 : ℝ)⁻¹) ^ (n / 10) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        field_simp [h2]

private theorem caseA_mcdiarmid_fixed {n : ℕ} (hn : 1 ≤ n)
    (M : Fin n → (Fin (llpyBlockBits n) → Bool) → ℝ)
    (S : Fin n → Finset (Fin (llpyBlockBits n) → Bool))
    (CA : Finset (Fin (llpyWordBits n) → Bool))
    (q : (Fin n → Bool) → (Fin (llpyWordBits n) → Bool) → ℝ)
    (hq_nn : ∀ r v, 0 ≤ q r v) {T : ℝ} (hT : 0 < T) (hq_sum : ∀ r, ∑ v, q r v ≤ T)
    {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 ≤ ε₀)
    (hM_nn : ∀ i x, 0 ≤ M i x) (hM_sum : ∀ i, ∑ x, M i x ≤ T)
    (hS_light : ∀ i x, x ∉ S i → M i x ≤ δ)
    (hM_ge : ∀ (i : Fin n) (x : Fin (llpyBlockBits n) → Bool),
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ v ∈ CA, (if llpyBlockOfWord n v i = x then ∑ r : Fin n → Bool, q r v else 0) ≤ M i x)
    (hCA_light : ∀ v ∈ CA,
      (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card < (9 * n + 9) / 10)
    (hH : {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∈ S p.1} → Bool) :
    let Light := {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∉ S p.1}
    ((Finset.univ.filter fun hL : Light → Bool =>
        T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε₀ ≤
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ v ∈ CA, q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v).card : ℝ) /
      (Fintype.card (Light → Bool) : ℝ) ≤
      Real.exp (-2 * ε₀ ^ 2 / (δ * (n : ℝ) * T)) := by
  classical
  intro Light
  let Coord := Fin n × (Fin (llpyBlockBits n) → Bool)
  let f : (Light → Bool) → ℝ := fun hL =>
    ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, q (llpyFunc n ((llpyHashSplitEquiv S).symm (hH, hL)) v) v
  let c : Light → ℝ := fun p => M p.1.1 p.1.2
  have hbd : HasBoundedDifferences f c := by
    intro hL p a
    let H1 := (llpyHashSplitEquiv S).symm (hH, Function.update hL p a)
    let H0 := (llpyHashSplitEquiv S).symm (hH, hL)
    have hH_eq (i : Fin n) (x : Fin (llpyBlockBits n) → Bool)
        (hne : (i, x) ≠ p.1) : H1 i x = H0 i x := by
      dsimp only [H1, H0, llpyHashSplitEquiv, Equiv.coe_fn_symm_mk]
      by_cases hx : x ∈ S i
      · simp [hx]
      · simp only [dite_eq_right hx]
        exact Function.update_of_ne (fun h => hne (congrArg Subtype.val h)) _ _
    have hdiff_v (v : Fin (llpyWordBits n) → Bool) (_hv : v ∈ CA) :
        |q (llpyFunc n H1 v) v - q (llpyFunc n H0 v) v| ≤
          if llpyBlockOfWord n v p.1.1 = p.1.2 then ∑ r : Fin n → Bool, q r v else 0 := by
      by_cases hhit : llpyBlockOfWord n v p.1.1 = p.1.2
      · rw [ite_eq_left hhit]
        have h1 := hq_nn (llpyFunc n H1 v) v
        have h0 := hq_nn (llpyFunc n H0 v) v
        have habs : |q (llpyFunc n H1 v) v - q (llpyFunc n H0 v) v| ≤
            max (q (llpyFunc n H1 v) v) (q (llpyFunc n H0 v) v) := by
          rw [abs_le]
          constructor
          · linarith [le_max_right (q (llpyFunc n H1 v) v) (q (llpyFunc n H0 v) v)]
          · linarith [le_max_left (q (llpyFunc n H1 v) v) (q (llpyFunc n H0 v) v)]
        refine habs.trans (max_le ?_ ?_)
        · exact Finset.single_le_sum (fun r _ => hq_nn r v) (Finset.mem_univ _)
        · exact Finset.single_le_sum (fun r _ => hq_nn r v) (Finset.mem_univ _)
      · rw [ite_eq_right hhit]
        have hfeq : llpyFunc n H1 v = llpyFunc n H0 v := by
          funext i
          apply hH_eq
          intro heq
          obtain ⟨rfl, hx⟩ := Prod.mk.inj heq
          exact hhit hx
        rw [hfeq, sub_self, abs_zero]
    dsimp only [f, c]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹),
      ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hM_ge p.1.1 p.1.2)
    calc |∑ v ∈ CA, (q (llpyFunc n H1 v) v - q (llpyFunc n H0 v) v)|
        ≤ ∑ v ∈ CA, |q (llpyFunc n H1 v) v - q (llpyFunc n H0 v) v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ CA, if llpyBlockOfWord n v p.1.1 = p.1.2 then ∑ r : Fin n → Bool, q r v else 0 :=
          Finset.sum_le_sum fun v hv => hdiff_v v hv
  let pUnif : ∀ _ : Light, PMF Bool := fun _ => PMF.uniformOfFintype Bool
  have hmean : ∑ hL : Light → Bool, (Cslib.Probability.PMF.pi pUnif hL).toReal * f hL ≤
      T * ((2 : ℝ)⁻¹) ^ (n / 10) :=
    caseA_light_mean_le S CA hCA_light q hq_nn hq_sum hH
  have hcsq : ∑ p : Light, c p ^ 2 ≤ δ * (n : ℝ) * T := by
    have h1 : ∑ p : Light, c p ^ 2 ≤ ∑ p : Light, δ * c p := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hS_light p.1.1 p.1.2 p.2) (hM_nn p.1.1 p.1.2)
    have h2 : ∑ p : Light, c p ≤ (n : ℝ) * T := by
      calc ∑ p : Light, M p.1.1 p.1.2
          = ∑ p ∈ Finset.univ.filter (fun p : Coord => p.2 ∉ S p.1), M p.1 p.2 := by
            rw [← Finset.sum_subtype (Finset.univ.filter fun p : Coord => p.2 ∉ S p.1)
              (fun p => by simp) (f := fun p : Coord => M p.1 p.2)]
        _ ≤ ∑ p : Coord, M p.1 p.2 := Finset.sum_le_univ_sum_of_nonneg fun p => hM_nn p.1 p.2
        _ = ∑ i : Fin n, ∑ x : Fin (llpyBlockBits n) → Bool, M i x := Fintype.sum_prod_type _
        _ ≤ ∑ _i : Fin n, T := Finset.sum_le_sum fun i _ => hM_sum i
        _ = (n : ℝ) * T := by simp
    calc ∑ p : Light, c p ^ 2 ≤ δ * ∑ p : Light, c p := by rw [Finset.mul_sum]; exact h1
      _ ≤ δ * ((n : ℝ) * T) := mul_le_mul_of_nonneg_left h2 hδ.le
      _ = δ * (n : ℝ) * T := by ring
  by_cases hcz : ∑ p : Light, c p ^ 2 = 0
  · have hzero_bd : ∀ hL : Light → Bool, f hL ≤ T * ((2 : ℝ)⁻¹) ^ (n / 10) := by
      have hc0 : ∀ p : Light, c p = 0 := fun p => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (c p))).mp hcz p
          (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp this
      have hconst : ∀ hL₁ hL₂ : Light → Bool, f hL₁ = f hL₂ := by
        intro hL₁ hL₂
        have hpiece (s : Finset Light) : f (s.piecewise hL₁ hL₂) = f hL₂ := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert p s hp ih =>
            rw [Finset.piecewise_insert]
            have hstep := hbd (s.piecewise hL₁ hL₂) p (hL₁ p)
            rw [hc0 p, abs_nonpos_iff, sub_eq_zero] at hstep
            exact hstep.trans ih
        simpa using hpiece Finset.univ
      intro hL
      have havg : ∑ y, (Cslib.Probability.PMF.pi pUnif y).toReal * f y = f hL := by
        have heq : ∀ y, (Cslib.Probability.PMF.pi pUnif y).toReal * f y =
            ((Fintype.card (Light → Bool) : ℝ))⁻¹ * f hL := fun y => by
          dsimp only [pUnif]; rw [hconst y hL, pi_uniformBool_apply]
        simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hc : (Fintype.card (Light → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hc]
      linarith
    by_cases hεpos : 0 < ε₀
    · have hempty : (Finset.univ.filter fun hL : Light → Bool =>
          T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε₀ ≤ f hL) = ∅ := by
        ext hL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        linarith [hzero_bd hL]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
    · have hεz : ε₀ = 0 := by linarith
      simp only [hεz, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero]
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  · have hmc := hbd.pi_ge_mean_add pUnif hε₀
    have hsub : {hL : Light → Bool | T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε₀ ≤ f hL} ⊆
        {hL : Light → Bool |
          (∑ y, (Cslib.Probability.PMF.pi pUnif y).toReal * f y) + ε₀ ≤ f hL} := by
      intro hL hhL; dsimp only [Set.mem_ofPred_eq] at hhL ⊢; linarith
    have htop : (Cslib.Probability.PMF.pi pUnif).toOuterMeasure
          {hL : Light → Bool |
            (∑ y, (Cslib.Probability.PMF.pi pUnif y).toReal * f y) + ε₀ ≤ f hL} ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply_fintype]
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun y _ => ?_)
      simp only [Set.indicator]
      split_ifs
      · exact PMF.apply_lt_top _ _
      · exact ENNReal.zero_lt_top
    have hmono : ((Cslib.Probability.PMF.pi pUnif).toOuterMeasure
          {hL : Light → Bool | T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε₀ ≤ f hL}).toReal ≤
        ((Cslib.Probability.PMF.pi pUnif).toOuterMeasure
          {hL : Light → Bool |
            (∑ y, (Cslib.Probability.PMF.pi pUnif y).toReal * f y) + ε₀ ≤ f hL}).toReal :=
      ENNReal.toReal_mono htop ((Cslib.Probability.PMF.pi pUnif).toOuterMeasure.mono hsub)
    rw [pi_uniformBool_toOuterMeasure] at hmono
    refine hmono.trans (hmc.trans ?_)
    have hcpos : 0 < ∑ p : Light, c p ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hcz)
    have hden_pos : 0 < δ * (n : ℝ) * T := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    refine Real.exp_le_exp.mpr ?_
    have hneg : -2 * ε₀ ^ 2 ≤ 0 := by have := sq_nonneg ε₀; linarith
    rw [div_le_div_iff₀ hcpos hden_pos]
    exact mul_le_mul_of_nonpos_left hcsq hneg

private theorem caseA_mcdiarmid_avg {n : ℕ}
    (S : Fin n → Finset (Fin (llpyBlockBits n) → Bool))
    (P : llpyHashType n → Prop) [DecidablePred P] (B : ℝ)
    (hfixed : ∀ hH : {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∈ S p.1} → Bool,
      ((Finset.univ.filter fun hL :
          {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∉ S p.1} → Bool =>
        P ((llpyHashSplitEquiv S).symm (hH, hL))).card : ℝ) /
        (Fintype.card ({p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∉ S p.1} → Bool) : ℝ) ≤
        B) :
    ((Finset.univ.filter fun H : llpyHashType n => P H).card : ℝ) /
      (Fintype.card (llpyHashType n) : ℝ) ≤ B := by
  let Heavy := {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∈ S p.1}
  let Light := {p : Fin n × (Fin (llpyBlockBits n) → Bool) // p.2 ∉ S p.1}
  let splitEquiv : llpyHashType n ≃ (Heavy → Bool) × (Light → Bool) := llpyHashSplitEquiv S
  have hbij : (Finset.univ.filter fun H : llpyHashType n => P H).card =
      ∑ hH : Heavy → Bool, (Finset.univ.filter fun hL : Light → Bool =>
        P (splitEquiv.symm (hH, hL))).card := by
    have h1 := Finset.card_bij
      (s := Finset.univ.filter fun H : llpyHashType n => P H)
      (t := Finset.univ.filter fun p : (Heavy → Bool) × (Light → Bool) =>
        P (splitEquiv.symm p))
      (fun H _ => splitEquiv H)
      (fun H hH => by
        rw [Finset.mem_filter] at hH ⊢
        exact ⟨Finset.mem_univ _, by simpa using hH.2⟩)
      (fun _ _ _ _ h => splitEquiv.injective h)
      (fun p hp => ⟨splitEquiv.symm p, by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2⟩, splitEquiv.apply_symm_apply p⟩)
    rw [h1]
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hcard_H : Fintype.card (llpyHashType n) =
      Fintype.card (Heavy → Bool) * Fintype.card (Light → Bool) := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
  rw [hbij, hcard_H, Nat.cast_sum, Nat.cast_mul, mul_comm (Fintype.card (Heavy → Bool) : ℝ),
    ← div_div, Finset.sum_div]
  calc (∑ hH : Heavy → Bool,
        ((Finset.univ.filter fun hL : Light → Bool =>
          P (splitEquiv.symm (hH, hL))).card : ℝ) /
          (Fintype.card (Light → Bool) : ℝ)) / (Fintype.card (Heavy → Bool) : ℝ)
      ≤ (∑ _hH : Heavy → Bool, B) / (Fintype.card (Heavy → Bool) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun hH _ => hfixed hH) (Nat.cast_nonneg _)
    _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card (Heavy → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp [hpos]

/-- Single-witness Case-A McDiarmid bound over uniformly random `H : llpyHashType n`. -/
theorem caseA_mcdiarmid_bound {n : ℕ} [DecidablePred (· ∈ primalBitCode n)] (hn : 1 ≤ n)
    (q : (Fin n → Bool) → (Fin (llpyWordBits n) → Bool) → ℝ)
    (hq_nn : ∀ r v, 0 ≤ q r v) {T : ℝ} (hT : 0 < T) (hq_sum : ∀ r, ∑ v, q r v ≤ T)
    {δ ε₀ : ℝ} (hδ : 0 < δ) (hε₀ : 0 ≤ ε₀) :
    let M (i : Fin n) (x : Fin (llpyBlockBits n) → Bool) : ℝ :=
      ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool,
        ∑ v : Fin (llpyWordBits n) → Bool,
          if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then q r v else 0
    let S (i : Fin n) : Finset (Fin (llpyBlockBits n) → Bool) :=
      Finset.univ.filter fun x => δ < M i x
    let tAgree := (9 * n + 9) / 10
    let CA : Finset (Fin (llpyWordBits n) → Bool) :=
      Finset.univ.filter fun v =>
        z2VecOfBool n v ∈ primalBitCode n ∧
        (Finset.univ.filter fun i : Fin n => llpyBlockOfWord n v i ∈ S i).card < tAgree
    let XA (H : llpyHashType n) : ℝ :=
      ((2 : ℝ) ^ n)⁻¹ * ∑ v ∈ CA, q (llpyFunc n H v) v
    ((Finset.univ.filter fun H : llpyHashType n =>
        T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε₀ ≤ XA H).card : ℝ) /
      (Fintype.card (llpyHashType n) : ℝ) ≤
      Real.exp (-2 * ε₀ ^ 2 / (δ * (n : ℝ) * T)) := by
  classical
  intro M S tAgree CA XA
  have hM_nn (i : Fin n) (x : Fin (llpyBlockBits n) → Bool) : 0 ≤ M i x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact hq_nn _ _; exact le_rfl])
  have hM_sum (i : Fin n) : ∑ x : Fin (llpyBlockBits n) → Bool, M i x ≤ T := by
    dsimp only [M]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner (r : Fin n → Bool) :
        (∑ x : Fin (llpyBlockBits n) → Bool, ∑ v : Fin (llpyWordBits n) → Bool,
          if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then q r v else 0) ≤
          T := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ v : Fin (llpyWordBits n) → Bool, q r v := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.sum_eq_single (llpyBlockOfWord n v i)]
            · split_ifs
              · exact le_rfl
              · exact hq_nn r v
            · intro x _ hne; rw [ite_eq_right fun h => hne h.2.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ ≤ T := hq_sum r
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ r : Fin n → Bool, _
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _r : Fin n → Bool, T :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hinner r) (by positivity)
      _ = T := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
          field_simp [h2]
  have hS_light (i : Fin n) (x : Fin (llpyBlockBits n) → Bool) (hx : x ∉ S i) : M i x ≤ δ := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact hx
  have hM_ge (i : Fin n) (x : Fin (llpyBlockBits n) → Bool) :
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ v ∈ CA, (if llpyBlockOfWord n v i = x then ∑ r : Fin n → Bool, q r v else 0) ≤ M i x := by
    dsimp only [M]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (∑ v ∈ CA, if llpyBlockOfWord n v i = x then ∑ r : Fin n → Bool, q r v else 0)
        ≤ ∑ v : Fin (llpyWordBits n) → Bool,
            if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then
              ∑ r : Fin n → Bool, q r v
            else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg
            fun _ _ => hq_nn _ _)
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv.1).2.1, hv.2⟩
      _ = ∑ r : Fin n → Bool, ∑ v : Fin (llpyWordBits n) → Bool,
            if z2VecOfBool n v ∈ primalBitCode n ∧ llpyBlockOfWord n v i = x then q r v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> simp
  exact caseA_mcdiarmid_avg S (fun H => T * ((2 : ℝ)⁻¹) ^ (n / 10) + ε₀ ≤ XA H)
    (Real.exp (-2 * ε₀ ^ 2 / (δ * (n : ℝ) * T))) fun hH =>
    caseA_mcdiarmid_fixed hn M S CA q hq_nn hT hq_sum hδ hε₀ hM_nn hM_sum hS_light hM_ge
      (fun v hv => (Finset.mem_filter.mp hv).2.2) hH

end LLPY

end Papers.arxiv_2504_19470
