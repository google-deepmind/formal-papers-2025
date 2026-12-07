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

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# Section 5.1 Formalization Note: Per-Draw vs. Averaged Distributional Oracle Classes

This module documents the Section 5.1 `QMA^D` vs. `PQP^D` distributional-oracle distinctions in
Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`):

1. **Single-draw Marriott–Watrous amplification fails on averaged `QMA^D`**
   (`section51_per_draw_mw_counterexample`).
2. **The Section 5.1 prose remark `QMA^D ⊆ PQP^D` (`quantum_oracle.tex:413`) is false under the
   draw-averaged definitions** (`exists_distributionalOracle_QMA_not_subset_PQP`), whereas the
   per-draw inclusion holds both for `r`-independent witnesses
   (`PromiseQMASharedWitnessPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle`) and
   for `r`-dependent witnesses
   (`PromiseQMAPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle`).

See also `Papers.arxiv_2504_19470.Section51PSPACECounterexample` for the companion Lemma 5.1
separation showing that `indexedDistOracle D` is necessary for draw-averaged `PQP^D ⊆ PSPACE^D`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Finset Turing.MultiTapeTM

/-- **Section 5.1 compiling witness**: there exists a non-degenerate distributional oracle `D`,
a uniform verifier `V` (width `n + 2`, witness length `0`), and a NO-instance input `x = [true]`
whose averaged acceptance probability over `D` is `1/4 ≤ 1/3`, yet on `1/4` of all draws `r` the
per-draw acceptance probability is identically `1`. Consequently, any per-draw amplification map
`f : ℝ → ℝ` satisfying `f 1 = 1` and `∀ p ≥ 0, 0 ≤ f p` (such as Marriott–Watrous amplification
applied to a single draw `D.oracle r`) has `r`-averaged value `≥ 1/4 > 2^{-(q + 2)}`, so the
Section 5.1 `QMA^D ⊆ PQP^D` reduction holds for per-draw `QMA^D`
(`PromiseQMAPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle` in `QMAToPQP`) rather
than directly by single-draw Marriott–Watrous on averaged `QMA^D`. -/
theorem section51_per_draw_mw_counterexample :
    ∃ (D : DistributionalOracle) (V : UniformUnitaryOracleVerifierFamily),
      -- Non-degeneracy: `D` has `2` random index bits per level and varies across draws.
      (∀ n, D.indexBits n = 2) ∧
      (∃ r₁ r₂ q, D.oracle r₁ q ≠ D.oracle r₂ q) ∧
      -- On `x = [true]`, averaged `QMA^D` acceptance is `1/4 ≤ 1/3`, yet any nonnegative per-draw
      -- amplification map `f` fixing `1` retains average `≥ 1/4`.
      ∀ (ψ : Qubits (V.witnessLength 1)), ‖ψ‖ = 1 →
        D.verifierAcceptProb V [true] ψ = (1 : ℝ) / 4 ∧
        ∀ (f : ℝ → ℝ), (∀ p, 0 ≤ p → 0 ≤ f p) → f 1 = 1 →
          (1 : ℝ) / 4 ≤ D.expectUpTo (V.width 1) fun r =>
            f (V.acceptProb (classicalPhaseOracle (D.oracle r)) [true] ψ) := by
  let D : DistributionalOracle :=
    { indexBits := fun _ => 2
      polyIndexBits := ⟨Polynomial.C 2, fun _ => by simp⟩
      oracle := fun r q =>
        match q with
        | [] => r 0 0 && r 0 1
        | false :: rest =>
          if rest = List.replicate rest.length false then r rest.length 0 else false
        | true :: rest =>
          if rest = List.replicate rest.length false then r rest.length 1 else false
      local_dep := fun r₁ r₂ q h => by
        cases q with
        | nil => simp [h 0 (Nat.zero_le _)]
        | cons b rest =>
          cases b
          · simp only; split_ifs
            · exact congrFun (h rest.length (by simp)) 0
            · rfl
          · simp only; split_ifs
            · exact congrFun (h rest.length (by simp)) 1
            · rfl }
  let gatesV (n : ℕ) : List UnitaryOracleGateCode :=
    oracleKickbackCodes (n + 1) [] ++ embedClassicalCodes (swapCodes (n + 1))
  have hwfV (n : ℕ) : ∀ g ∈ gatesV n, g.WellFormed (n + 2) := by
    intro g hg
    unfold gatesV at hg; rw [List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [oracleKickbackCodes_eq] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        simp [UnitaryOracleGateCode.wellFormed_gate,
          UnitaryOracleGateCode.wellFormed_oracle_some, PhaseGateCode.WellFormed,
            GateCode.WellFormed]
    · exact wellFormed_embedClassicalCodes (isClassical_swapCodes (by omega) (by omega)) g hg
  have hptV : ComputableInPolyTime gatesV encUnary (encList encUnitaryOracleGateCode) := by
    have hH : ComputableInPolyTime
        (fun n => UnitaryOracleGateCode.gate (false, true, n + 1, []))
        encUnary encUnitaryOracleGateCode :=
      computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
    have horc : ComputableInPolyTime
        (fun n => UnitaryOracleGateCode.oracle .fwd (some (n + 1)) [])
        encUnary encUnitaryOracleGateCode := by
      have hpay : ComputableInPolyTime
          (fun n => (OracleOpKind.fwd, some (n + 1), ([] : List ℕ)))
          encUnary encOracleCallPayload :=
        (ComputableInPolyTime.const OracleOpKind.fwd).prod
          (((ComputableInPolyTime.optionSome encUnary).comp
            ComputableInPolyTime.unary_succ).prod (ComputableInPolyTime.const []))
      exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
        hpay).of_enc_eq fun _ => rfl
    have hkick : ComputableInPolyTime (fun n => oracleKickbackCodes (n + 1) [])
        encUnary (encList encUnitaryOracleGateCode) := by
      simp only [oracleKickbackCodes_eq]; fun_prop
    have hsw : ComputableInPolyTime (fun n => embedClassicalCodes (swapCodes (n + 1)))
        encUnary (encList encUnitaryOracleGateCode) :=
      computableInPolyTime_embedClassicalCodes (by unfold swapCodes swapWireCodes; fun_prop)
    exact (ComputableInPolyTime.listAppend encUnitaryOracleGateCode).comp (hkick.prod hsw)
  let V : UniformUnitaryOracleVerifierFamily :=
    { width := fun n => n + 2
      witnessLength := fun _ => 0
      gates := gatesV
      le_width := fun n => by omega
      add_witnessLength_le := fun n => by omega
      width_pos := fun n => by omega
      wellFormed := hwfV
      computableInPolyTime_width := by fun_prop
      computableInPolyTime_witnessLength := by fun_prop
      computableInPolyTime_gates := hptV }
  refine ⟨D, V, fun _ => rfl, ?_, fun ψ hψ => ?_⟩
  · refine ⟨fun _ _ => true, fun _ _ => false, [], ?_⟩
    simp [D]
  · have hacc (r : ∀ n, Fin (D.indexBits n) → Bool) :
        V.acceptProb (classicalPhaseOracle (D.oracle r)) [true] ψ =
          if r 0 0 && r 0 1 then 1 else 0 := by
      have hψ_eq : ψ = ψ.ofLp Fin.elim0 • ket Fin.elim0 := by
        conv_lhs => rw [← sum_smul_ket ψ]
        rw [Finset.sum_eq_single Fin.elim0]
        · intro s _ hs; exact absurd (Subsingleton.elim s Fin.elim0) hs
        · intro h; exact absurd (Finset.mem_univ _) h
      have hnorm_c : ‖ψ.ofLp Fin.elim0‖ ^ 2 = 1 := by
        have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        rwa [Finset.sum_eq_single Fin.elim0
          (fun s _ hs => absurd (Subsingleton.elim s Fin.elim0) hs)
          (fun h => absurd (Finset.mem_univ _) h)] at h1
      have hinit : embedState (V.witnessQubits 1) (inputState 3 [true]) ψ =
          ψ.ofLp Fin.elim0 • ket (inputState 3 [true]) := by
        conv_lhs => rw [hψ_eq]
        rw [map_smul, embedState_ket]
        exact congrArg (ψ.ofLp Fin.elim0 • ·) (congrArg ket (funext fun p =>
          glue_of_not _ _ _ fun i => Fin.elim0 i))
      have hsw_cl : IsClassical 3 (swapCodes 2) := isClassical_swapCodes (by omega) (by omega)
      have h0_2 : inputState 3 [true] ⟨2, by omega⟩ = false := by simp [inputState]
      have heval : (ofOracleCodes 3 (classicalPhaseOracle (D.oracle r)) (gatesV 1)).eval
          (embedState (V.witnessQubits 1) (inputState 3 [true]) ψ) =
          ψ.ofLp Fin.elim0 • ket (classicalRun (swapCodes 2)
            (Function.update (inputState 3 [true]) ⟨2, by omega⟩ (r 0 0 && r 0 1))) := by
        rw [hinit, map_smul]
        congr 1
        unfold gatesV
        rw [ofOracleCodes_append, Circuit.eval_append,
          eval_oracleKickbackCodes_ket (D.oracle r) 2 [] (by omega : 2 < 3)
            (fun _ h => by simp at h) (by simp) (inputState 3 [true]) h0_2,
          eval_embedClassicalCodes_ket _ hsw_cl]
        simp [D]
      simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq]
      change measureProb
          ((ofOracleCodes 3 (classicalPhaseOracle (D.oracle r)) (gatesV 1)).eval
            (embedState (V.witnessQubits 1) (inputState 3 [true]) ψ))
          (accepting 3) = _
      rw [heval, measureProb_smul, hnorm_c, one_mul, measureProb_ket]
      have hmem : classicalRun (swapCodes 2)
          (Function.update (inputState 3 [true]) ⟨2, by omega⟩ (r 0 0 && r 0 1)) ∈ accepting 3 ↔
          (r 0 0 && r 0 1) = true := by
        rw [mem_accepting (by omega : 0 < 3),
          ← readBit_of_lt (classicalRun (swapCodes 2)
            (Function.update (inputState 3 [true]) ⟨2, by omega⟩ (r 0 0 && r 0 1)))
            (by omega : 0 < 3),
          readBit_classicalRun_swapCodes (by omega) (by omega),
          readBit_of_lt _ (by omega : 2 < 3), Function.update_self]
      by_cases hb : (r 0 0 && r 0 1) = true
      · rw [ite_eq_left (hmem.mpr hb), ite_eq_left hb]
      · rw [ite_eq_right (mt hmem.mp hb), ite_eq_right hb]
    let RAll := ∀ m : Fin 4, Fin (D.indexBits m.1) → Bool
    have hcard_R : (Fintype.card RAll : ℝ) = 256 := by
      simp [RAll, D, Fintype.card_bool, Fintype.card_fin]
    let GoodR : Finset RAll := Finset.univ.filter fun r => r 0 0 = true ∧ r 0 1 = true
    have hcard_Good : (GoodR.card : ℝ) = 64 := by
      have hbij : GoodR.card =
          Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool) × (Fin 2 → Bool)) :=
        Finset.card_bij (fun r _ => (r 1, r 2, r 3))
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ heq => by
            obtain ⟨h1, h2, h3⟩ := Prod.mk.inj heq |>.imp id Prod.mk.inj
            have hg1 := (Finset.mem_filter.mp hr₁).2
            have hg2 := (Finset.mem_filter.mp hr₂).2
            funext m b
            fin_cases m
            · fin_cases b
              · exact hg1.1.trans hg2.1.symm
              · exact hg1.2.trans hg2.2.symm
            · exact congrFun h1 b
            · exact congrFun h2 b
            · exact congrFun h3 b)
          (fun ⟨a, b, c⟩ _ =>
            ⟨fun m => match m with
              | ⟨0, _⟩ => fun _ => true | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩)
      rw [hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      norm_num
    have hpart1 : (∑ r : RAll,
          if D.extendPrefix 3 r 0 0 && D.extendPrefix 3 r 0 1 then (1 : ℝ) else 0) /
          (Fintype.card RAll : ℝ) = (1 : ℝ) / 4 := by
      have hfilt : (∑ r : RAll,
            if D.extendPrefix 3 r 0 0 && D.extendPrefix 3 r 0 1 then (1 : ℝ) else 0) =
          (GoodR.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact congrArg Nat.cast (congrArg Finset.card (by
          ext r; simp [GoodR, DistributionalOracle.extendPrefix_of_le]))
      rw [hfilt, hcard_Good, hcard_R]; norm_num
    constructor
    · simp only [DistributionalOracle.verifierAcceptProb_eq_expectUpTo,
      DistributionalOracle.expectUpTo_eq_div]
      change (∑ r : RAll,
          V.acceptProb (classicalPhaseOracle (D.oracle (D.extendPrefix 3 r))) [true] ψ) /
          (Fintype.card RAll : ℝ) = 1 / 4
      simp_rw [hacc]
      exact hpart1
    · intro f hf_nn hf1
      simp only [DistributionalOracle.expectUpTo_eq_div]
      change (1 : ℝ) / 4 ≤ (∑ r : RAll, f (V.acceptProb (classicalPhaseOracle
          (D.oracle (D.extendPrefix 3 r))) [true] ψ)) / (Fintype.card RAll : ℝ)
      simp_rw [hacc]
      rw [← hpart1]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)
      by_cases hb : (D.extendPrefix 3 r 0 0 && D.extendPrefix 3 r 0 1) = true
      · rw [ite_eq_left hb, hf1]
      · rw [ite_eq_right hb]; exact hf_nn 0 le_rfl

/-! ### Part 2: Averaged `QMA^D ⊄ PQP^D` (`Section 5.1`, `quantum_oracle.tex:413`) -/

section AveragedQMANotSubsetPQP

private theorem countable_polynomial_nat : Countable (Polynomial ℕ) :=
  Function.Injective.countable
    (f := fun p : Polynomial ℕ => (List.range (p.natDegree + 1)).map p.coeff) fun p q h => by
      ext k
      have hlen : p.natDegree = q.natDegree := by
        have := congrArg List.length h
        simp only [List.length_map, List.length_range] at this
        omega
      by_cases hk : k < p.natDegree + 1
      · have := congrArg (fun l => l[k]?) h
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hk,
          List.getElem?_range (by omega)] at this
        exact Option.some.inj this
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]


private theorem extendPrefix_update (D : DistributionalOracle) (M n : ℕ) (hn : n ≤ M)
    (r : ∀ m : Fin (M + 1), Fin (D.indexBits m.1) → Bool) (u : Fin (D.indexBits n) → Bool) :
    D.extendPrefix M (Function.update r ⟨n, Nat.lt_succ_of_le hn⟩ u) =
      Function.update (D.extendPrefix M r) n u := by
  funext m
  by_cases hmn : m = n
  · subst hmn
    simp [DistributionalOracle.extendPrefix_of_le, hn]
  · rw [Function.update_of_ne hmn]
    by_cases hm : m ≤ M
    · have hne : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (M + 1)) ≠ ⟨n, Nat.lt_succ_of_le hn⟩ := by
        intro h; exact hmn (congrArg Fin.val h)
      simp [DistributionalOracle.extendPrefix_of_le, hm, Function.update_of_ne hne]
    · simp [DistributionalOracle.extendPrefix_of_gt, Nat.lt_of_not_ge hm]

private theorem expectUpTo_split_coord (D : DistributionalOracle) (M n : ℕ) (hn : n ≤ M)
    (f : (∀ m, Fin (D.indexBits m) → Bool) → ℝ) :
    D.expectUpTo M f =
      (∑ u : Fin (D.indexBits n) → Bool,
        D.expectUpTo M fun r => f (Function.update r n u)) /
        (Fintype.card (Fin (D.indexBits n) → Bool) : ℝ) := by
  let RAll := ∀ m : Fin (M + 1), Fin (D.indexBits m.1) → Bool
  let n₀ : Fin (M + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  let C : ℕ := Fintype.card (Fin (D.indexBits n) → Bool)
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hRpos : (0 : ℝ) < (Fintype.card RAll : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinner (u : Fin (D.indexBits n) → Bool) :
      (∑ r : RAll, f (Function.update (D.extendPrefix M r) n u)) =
        (C : ℝ) * ∑ r' ∈ Finset.univ.filter (fun r' : RAll => r' n₀ = u),
          f (D.extendPrefix M r') := by
    let Sub := {r' : RAll // r' n₀ = u}
    let e : RAll ≃ (Fin (D.indexBits n) → Bool) × Sub :=
      { toFun := fun r => (r n₀, ⟨Function.update r n₀ u, Function.update_self n₀ u r⟩)
        invFun := fun p => Function.update p.2.1 n₀ p.1
        left_inv := fun r => by
          funext m
          by_cases hm : m = n₀
          · subst hm; simp
          · simp [hm]
        right_inv := fun ⟨v, ⟨r', hr'⟩⟩ => by
          refine Prod.ext (by simp) (Subtype.ext (funext fun m => ?_))
          by_cases hm : m = n₀
          · subst hm; simp [hr']
          · simp [hm] }
    have h1 : (∑ r : RAll, f (Function.update (D.extendPrefix M r) n u)) =
        ∑ p : (Fin (D.indexBits n) → Bool) × Sub, f (D.extendPrefix M p.2.1) := by
      refine Fintype.sum_equiv e _ _ fun r => ?_
      rw [← extendPrefix_update D M n hn r u]
      rfl
    rw [h1, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    refine (Finset.sum_subtype (Finset.univ.filter fun r' : RAll => r' n₀ = u)
      (fun r' => by simp) (fun r' => f (D.extendPrefix M r'))).symm
  have hsum : (∑ u : Fin (D.indexBits n) → Bool,
      ∑ r : RAll, f (Function.update (D.extendPrefix M r) n u)) =
      (C : ℝ) * ∑ r' : RAll, f (D.extendPrefix M r') := by
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_fiberwise Finset.univ (fun r' : RAll => r' n₀)
      (fun r' => f (D.extendPrefix M r'))
  simp only [DistributionalOracle.expectUpTo_eq_div]
  rw [← Finset.sum_div, hsum, div_div, mul_comm (Fintype.card RAll : ℝ) (C : ℝ),
    mul_div_mul_left _ _ hCpos.ne']

private def castIndexBits {D : DistributionalOracle} {a b : ℕ} (h : a = b)
    (f : Fin (D.indexBits a) → Bool) : Fin (D.indexBits b) → Bool :=
  h ▸ f

private theorem castIndexBits_heq {D : DistributionalOracle} {a b : ℕ} (h : a = b)
    (f : Fin (D.indexBits a) → Bool) : castIndexBits h f ≍ f := by
  subst h; rfl

private theorem expectUpTo_le_eq (D : DistributionalOracle) {S₁ S₂ : ℕ} (hS : S₁ ≤ S₂)
    (f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ)
    (hf : ∀ r₁ r₂, (∀ m ≤ S₁, r₁ m = r₂ m) → f r₁ = f r₂) :
    D.expectUpTo S₂ f = D.expectUpTo S₁ f := by
  let R₁ := ∀ m : Fin (S₁ + 1), Fin (D.indexBits m.1) → Bool
  let R₂ := ∀ m : Fin (S₂ + 1), Fin (D.indexBits m.1) → Bool
  let RTail := ∀ m : Fin (S₂ - S₁), Fin (D.indexBits (S₁ + 1 + m.1)) → Bool
  let e : R₂ ≃ R₁ × RTail :=
    { toFun := fun r => (fun m => r ⟨m.1, by omega⟩, fun m => r ⟨S₁ + 1 + m.1, by omega⟩)
      invFun := fun p m =>
        if h : m.1 ≤ S₁ then p.1 ⟨m.1, Nat.lt_succ_of_le h⟩
        else castIndexBits (by omega : S₁ + 1 + (m.1 - (S₁ + 1)) = m.1)
          (p.2 ⟨m.1 - (S₁ + 1), by omega⟩)
      left_inv := fun r => by
        funext m
        by_cases h : m.1 ≤ S₁
        · simp [h]
        · simp only [h, ↓reduceDIte]
          apply eq_of_heq
          refine (castIndexBits_heq _ _).trans ?_
          have hfin : (⟨S₁ + 1 + (m.1 - (S₁ + 1)), by omega⟩ : Fin (S₂ + 1)) = m :=
            Fin.ext (by dsimp only; omega)
          have hcong : ∀ {i j : Fin (S₂ + 1)}, i = j → r i ≍ r j := fun hij => by subst hij; rfl
          exact hcong hfin
      right_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
        · have hm : m.1 ≤ S₁ := Nat.lt_succ_iff.mp m.2
          simp [hm]
        · have hnot : ¬(S₁ + 1 + m.1 ≤ S₁) := by omega
          simp only [hnot, ↓reduceDIte]
          apply eq_of_heq
          refine (castIndexBits_heq _ _).trans ?_
          have hfin : (⟨S₁ + 1 + m.1 - (S₁ + 1), by omega⟩ : Fin (S₂ - S₁)) = m :=
            Fin.ext (by dsimp only; omega)
          have hcong : ∀ {i j : Fin (S₂ - S₁)}, i = j → p₂ i ≍ p₂ j := fun hij => by
            subst hij; rfl
          exact hcong hfin }
  have hsum : ∑ r : R₂, f (D.extendPrefix S₂ r) =
      (Fintype.card RTail : ℝ) * ∑ r₁ : R₁, f (D.extendPrefix S₁ r₁) := by
    have h1 : ∑ r : R₂, f (D.extendPrefix S₂ r) =
        ∑ p : R₁ × RTail, f (D.extendPrefix S₁ p.1) := by
      refine Fintype.sum_equiv e _ _ fun r => hf _ _ fun m hm => ?_
      simp [e, DistributionalOracle.extendPrefix_of_le, hm, hm.trans hS]
    rw [h1, Fintype.sum_prod_type_right]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card R₂ : ℝ) = (Fintype.card RTail : ℝ) * (Fintype.card R₁ : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (by rw [Fintype.card_prod, mul_comm])
  have hTpos : (0 : ℝ) < (Fintype.card RTail : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [DistributionalOracle.expectUpTo_eq_div]
  rw [hsum, hcard, mul_div_mul_left _ _ hTpos.ne']

/-- Reversible Toffoli prefix-AND gadget computing `AND_{i < n} x_i` on qubit `accBase + n`. -/
private def andPrefixCodes (n accBase : ℕ) : List GateCode :=
  (false, accBase, []) ::
    (List.range n).map fun i => (false, accBase + i + 1, [i, accBase + i])

private theorem isClassical_andPrefixCodes {W n accBase : ℕ}
    (hn : n ≤ accBase) (hW : accBase + n < W) :
    IsClassical W (andPrefixCodes n accBase) := by
  rw [andPrefixCodes, IsClassical.cons]
  refine ⟨⟨rfl, by simp [GateCode.WellFormed]; omega⟩, fun g hg => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hi
  refine ⟨rfl, ?_⟩
  simp only [GateCode.WellFormed, List.length_cons, List.length_nil, Nat.reduceAdd,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or,
    List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
  refine ⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega, by omega⟩

private theorem readBit_classicalRun_andPrefixCodes {W n accBase : ℕ}
    (hn : n ≤ accBase) (hW : accBase + n < W) (X : Fin W → Bool)
    (hzero : ∀ j ≤ n, readBit X (accBase + j) = false) :
    (readBit (classicalRun (andPrefixCodes n accBase) X) (accBase + n) =
        decide (∀ i < n, readBit X i = true)) ∧
      (∀ p, (p < accBase ∨ accBase + n < p) →
        readBit (classicalRun (andPrefixCodes n accBase) X) p = readBit X p) := by
  have hne_tgt : ∀ k ≤ n, ∀ p, (p < accBase ∨ accBase + k < p) →
      ∀ g ∈ ((false, accBase, []) ::
        (List.range k).map fun i => (false, accBase + i + 1, [i, accBase + i])),
        GateCode.target g ≠ p := by
    intro k hk p hp g hg
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hg
    rcases hg with rfl | ⟨i, hi, rfl⟩
    · simp only [GateCode.target_mk]; omega
    · simp only [GateCode.target_mk]; omega
  have hmain : ∀ k ≤ n,
      readBit (classicalRun ((false, accBase, []) ::
        (List.range k).map fun i => (false, accBase + i + 1, [i, accBase + i])) X) (accBase + k) =
        decide (∀ i < k, readBit X i = true) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.map_nil, classicalRun_cons, classicalRun_nil,
        Nat.add_zero, readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        List.all_nil, Bool.and_true]
      have h0 := hzero 0 (Nat.zero_le n)
      simp only [Nat.add_zero] at h0
      rw [h0]
      simp only [show accBase < W by omega, and_self, decide_true, Bool.false_xor]
      symm
      exact decide_eq_true fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
        classicalRun_append, classicalRun_cons, classicalRun_nil]
      set Xk := classicalRun ((false, accBase, []) ::
        (List.range k).map fun i => (false, accBase + i + 1, [i, accBase + i])) X
      have hXk_k : readBit Xk (accBase + k) = decide (∀ i < k, readBit X i = true) :=
        ih (Nat.le_of_succ_le hk)
      have hXk_next : readBit Xk (accBase + k + 1) = false := by
        rw [readBit_classicalRun_of_forall_ne (hne_tgt k (Nat.le_of_succ_le hk) (accBase + k + 1)
          (Or.inr (by omega)))]
        exact hzero (k + 1) hk
      have hXk_in : readBit Xk k = readBit X k :=
        readBit_classicalRun_of_forall_ne (hne_tgt k (Nat.le_of_succ_le hk) k
          (Or.inl (by omega))) X
      rw [readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        show accBase + (k + 1) = accBase + k + 1 by omega, hXk_next, Bool.false_xor]
      simp only [show accBase + k + 1 < W by omega, and_self, decide_true, Bool.true_and,
        List.all_cons, List.all_nil, Bool.and_true, hXk_in, hXk_k]
      by_cases hall : ∀ i < k, readBit X i = true
      · simp only [decide_eq_true hall, Bool.and_true]
        by_cases hxk : readBit X k = true
        · simp only [hxk]
          symm
          exact decide_eq_true fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hall i hlt
            · exact hxk
        · simp only [Bool.eq_false_iff.mpr hxk]
          symm
          exact decide_eq_false fun h => hxk (h k (Nat.lt_succ_self k))
      · simp only [decide_eq_false hall, Bool.and_false]
        symm
        exact decide_eq_false fun h => hall fun i hi => h i (Nat.lt_succ_of_lt hi)
  refine ⟨hmain n le_rfl, fun p hp => ?_⟩
  exact readBit_classicalRun_of_forall_ne (hne_tgt n le_rfl p hp) X

private theorem computableInPolyTime_andPrefixCodes {accBase : ℕ → ℕ}
    (ha : ComputableInPolyTime accBase encUnary encUnary) :
    ComputableInPolyTime (fun n => andPrefixCodes n (accBase n))
      encUnary (encList encGateCode) := by
  have hhead : ComputableInPolyTime (fun n => ((false, accBase n, []) : GateCode))
      encUnary encGateCode := by fun_prop
  have hitem : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((false, p.1 + p.2 + 1, [p.2, p.1 + p.2]) : GateCode))
      (encPair encUnary encUnary) encGateCode := by fun_prop
  have hmap := ComputableInPolyTime.mapWith hitem ha
    (ComputableInPolyTime.range.comp ComputableInPolyTime.id')
  exact (ComputableInPolyTime.cons encGateCode).comp (hhead.prod hmap)

private theorem circuit_acceptProb_congr (C : UniformUnitaryOracleCircuitFamily)
    {U₁ U₂ : QuantumOracle} (x : List Bool)
    (h : ∀ m ≤ C.width x.length, U₁ m = U₂ m) :
    C.acceptProb U₁ x = C.acceptProb U₂ x := by
  simp only [UniformUnitaryOracleCircuitFamily.acceptProb_eq, oracleAcceptProb_eq]
  rw [ofOracleCodes_congr (C.gates x.length) fun m hm =>
    h m (hm.trans (C.maxOracleQueryWidth_le_width x.length))]

private theorem classicalPhaseOracle_eq_of_oracle_eq {O₁ O₂ : ClassicalOracle} {m : ℕ}
    (h : ∀ q : List Bool, q.length = m → O₁ q = O₂ q) :
    classicalPhaseOracle O₁ m = classicalPhaseOracle O₂ m := by
  apply Subtype.ext; ext y x
  simp only [classicalPhaseOracle_apply]
  congr 2
  rw [h (List.ofFn x) (List.length_ofFn)]

private def idx2 (u : Fin 2 → Bool) : Fin 4 :=
  ⟨(if u 0 then 1 else 0) + 2 * (if u 1 then 1 else 0), by
    cases u 0 <;> cases u 1 <;> simp⟩

private theorem idx2_injective : Function.Injective idx2 := by
  intro u₁ u₂ h
  have hv := congrArg Fin.val h
  simp only [idx2] at hv
  funext i
  fin_cases i <;>
    cases h10 : u₁ 0 <;> cases h11 : u₁ 1 <;>
    cases h20 : u₂ 0 <;> cases h21 : u₂ 1 <;>
    simp_all

private def defaultT (n : ℕ) (k : Fin 4) (j : Fin n) : Bool :=
  if j.1 = 0 then decide (k.1 % 2 = 1)
  else if j.1 = 1 then decide (k.1 / 2 = 1)
  else false

private theorem defaultT_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (defaultT n) := by
  intro k₁ k₂ h
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  simp only [defaultT, ↓reduceIte, Nat.one_ne_zero] at h0 h1
  apply Fin.ext
  have hm : k₁.1 % 2 = k₂.1 % 2 := by
    have hk1 := k₁.2; have hk2 := k₂.2
    by_cases h1m : k₁.1 % 2 = 1 <;> by_cases h2m : k₂.1 % 2 = 1 <;> simp_all
  have hd : k₁.1 / 2 = k₂.1 / 2 := by
    have hk1 := k₁.2; have hk2 := k₂.2
    by_cases h1d : k₁.1 / 2 = 1 <;> by_cases h2d : k₂.1 / 2 = 1 <;> simp_all; omega
  omega

private def diagQMADO (b : ℕ → Bool) (s : ∀ m, Fin m → Bool)
    (t : ∀ m, Fin 4 → (Fin m → Bool)) : DistributionalOracle where
  indexBits _ := 2
  polyIndexBits := ⟨Polynomial.C 2, fun _ => by simp⟩
  oracle r q :=
    match q with
    | true :: w =>
      if _ : 2 ≤ w.length then
        if b w.length then decide (w = List.ofFn (s w.length))
        else decide (w = List.ofFn (t w.length (idx2 (r w.length))))
      else false
    | false :: false :: rest =>
      if rest = List.replicate rest.length false then r rest.length 0 else false
    | false :: true :: rest =>
      if rest = List.replicate rest.length false then r rest.length 1 else false
    | _ => false
  local_dep r₁ r₂ q h := by
    rcases q with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · rfl
    · cases b0 <;> rfl
    · cases b0
      · cases b1 <;>
        · simp only
          split_ifs
          · exact congrFun (h rest.length (by simp only [List.length_cons]; omega)) _
          · rfl
      · simp only
        by_cases h2 : 2 ≤ (b1 :: rest).length
        · rw [dite_eq_left h2, dite_eq_left h2]
          by_cases hb : b (b1 :: rest).length
          · rw [ite_eq_left hb, ite_eq_left hb]
          · rw [ite_eq_right hb, ite_eq_right hb,
              h (b1 :: rest).length (by simp only [List.length_cons]; omega)]
        · rw [dite_eq_right h2, dite_eq_right h2]

private theorem expectUpTo_diagQMADO_congr
    {b₁ b₂ : ℕ → Bool} {s₁ s₂ : ∀ m, Fin m → Bool} {t₁ t₂ : ∀ m, Fin 4 → (Fin m → Bool)}
    (M : ℕ) {f g : (ℕ → Fin 2 → Bool) → ℝ}
    (h : ∀ r : ℕ → Fin 2 → Bool, f r = g r) :
    (diagQMADO b₁ s₁ t₁).expectUpTo M f = (diagQMADO b₂ s₂ t₂).expectUpTo M g := by
  change (diagQMADO b₁ s₁ t₁).expectUpTo M
      (fun r : ∀ n, Fin ((diagQMADO b₁ s₁ t₁).indexBits n) → Bool => f r) =
    (diagQMADO b₂ s₂ t₂).expectUpTo M
      (fun r : ∀ n, Fin ((diagQMADO b₂ s₂ t₂).indexBits n) → Bool => g r)
  rw [DistributionalOracle.expectUpTo_eq_div, DistributionalOracle.expectUpTo_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun r _ => h _

private def diagQMAGates (n : ℕ) : List UnitaryOracleGateCode :=
  embedClassicalCodes (andPrefixCodes n (2 * n + 1) ++ [(false, 2 * n, [])]) ++
    oracleKickbackCodes (3 * n + 2) (2 * n :: (List.range n).map (n + ·)) ++
    embedClassicalCodes
      ([(false, 3 * n + 3, [3 * n + 1, 3 * n + 2])] ++ swapCodes (3 * n + 3))

private def diagQMAVerifier : UniformUnitaryOracleVerifierFamily where
  width n := 3 * n + 4
  witnessLength n := n
  gates := diagQMAGates
  le_width n := by omega
  add_witnessLength_le n := by omega
  width_pos n := by omega
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_witnessLength := by fun_prop
  wellFormed n g hg := by
    unfold diagQMAGates at hg
    rw [List.mem_append, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · refine wellFormed_embedClassicalCodes ?_ g hg
      rw [IsClassical.append]
      refine ⟨isClassical_andPrefixCodes (by omega) (by omega), fun c hc => ?_⟩
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · simp only [oracleKickbackCodes_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · simp [UnitaryOracleGateCode.wellFormed_gate, PhaseGateCode.WellFormed,
          GateCode.WellFormed]
      · refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
          (List.nodup_range).map fun _ _ h => by omega⟩⟩, ?_⟩
        · simp only [List.mem_cons, List.mem_map, List.mem_range]
          rintro (h | ⟨j, hj, hEq⟩) <;> omega
        · intro h
          obtain ⟨j, hj, hEq⟩ := List.mem_map.mp h
          rw [List.mem_range] at hj
          omega
        · intro i hi
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
          rcases hi with rfl | rfl | ⟨j, hj, rfl⟩ <;> omega
      · simp [UnitaryOracleGateCode.wellFormed_gate, PhaseGateCode.WellFormed,
          GateCode.WellFormed]
    · refine wellFormed_embedClassicalCodes ?_ g hg
      rw [IsClassical.append]
      refine ⟨fun c hc => ?_, isClassical_swapCodes (by omega) (by omega)⟩
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  computableInPolyTime_gates := by
    have h1a := computableInPolyTime_andPrefixCodes (by fun_prop :
      ComputableInPolyTime (fun n => 2 * n + 1) encUnary encUnary)
    have h1b : ComputableInPolyTime (fun n => ([(false, 2 * n, [])] : List GateCode))
        encUnary (encList encGateCode) := by fun_prop
    have h1 := computableInPolyTime_embedClassicalCodes
      ((ComputableInPolyTime.listAppend encGateCode).comp (h1a.prod h1b))
    have h2 : ComputableInPolyTime
        (fun n => oracleKickbackCodes (3 * n + 2) (2 * n :: (List.range n).map (n + ·)))
        encUnary (encList encUnitaryOracleGateCode) := by
      have ha : ComputableInPolyTime (fun n => 3 * n + 2) encUnary encUnary := by fun_prop
      have h2n : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by fun_prop
      have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
          (encPair encUnary encUnary) encUnary := by fun_prop
      have hr : ComputableInPolyTime (fun n => 2 * n :: (List.range n).map (n + ·))
          encUnary (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp
          (h2n.prod (ComputableInPolyTime.mapWith hadd ComputableInPolyTime.id'
            ComputableInPolyTime.range))
      have ho : ComputableInPolyTime
          (fun n => UnitaryOracleGateCode.oracle .fwd (some (3 * n + 2))
            (2 * n :: (List.range n).map (n + ·)))
          encUnary encUnitaryOracleGateCode := by
        have hpay : ComputableInPolyTime
            (fun n => (OracleOpKind.fwd, some (3 * n + 2), 2 * n :: (List.range n).map (n + ·)))
            encUnary encOracleCallPayload :=
          (ComputableInPolyTime.const OracleOpKind.fwd).prod
            (((ComputableInPolyTime.optionSome encUnary).comp ha).prod hr)
        exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
          hpay).of_enc_eq fun _ => rfl
      have hH : ComputableInPolyTime
          (fun n => UnitaryOracleGateCode.gate (false, true, 3 * n + 2, []))
          encUnary encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      simp only [oracleKickbackCodes_eq]; fun_prop
    have h3cl : ComputableInPolyTime
        (fun n => [(false, 3 * n + 3, [3 * n + 1, 3 * n + 2])] ++ swapCodes (3 * n + 3))
        encUnary (encList encGateCode) := by
      have ht : ComputableInPolyTime
          (fun n => ([(false, 3 * n + 3, [3 * n + 1, 3 * n + 2])] : List GateCode))
          encUnary (encList encGateCode) := by fun_prop
      have hsw : ComputableInPolyTime (fun n => swapCodes (3 * n + 3))
          encUnary (encList encGateCode) := by
        unfold swapCodes swapWireCodes; fun_prop
      exact (ComputableInPolyTime.listAppend encGateCode).comp (ht.prod hsw)
    have h3 := computableInPolyTime_embedClassicalCodes h3cl
    have happ := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
    exact happ.comp ((happ.comp (h1.prod h2)).prod h3)

private theorem diagQMAVerifier_witnessQubits_val (n : ℕ) (j : Fin n) :
    (diagQMAVerifier.witnessQubits n j).1 = n + j.1 :=
  congrArg Fin.val (UniformUnitaryOracleVerifierFamily.witnessQubits_apply diagQMAVerifier n j)

private theorem diagQMAVerifier_eval_ket (O : ClassicalOracle) (x : List Bool)
    (z : Fin x.length → Bool) :
    ∃ X3 : Fin (diagQMAVerifier.width x.length) → Bool,
      (ofOracleCodes (diagQMAVerifier.width x.length) (classicalPhaseOracle O)
          (diagQMAGates x.length)).eval
          (ket (glue (diagQMAVerifier.witnessQubits x.length) z
            (inputState (diagQMAVerifier.width x.length) x))) = ket X3 ∧
        (X3 ∈ accepting (diagQMAVerifier.width x.length) ↔
          x = List.replicate x.length true ∧ O (true :: List.ofFn z) = true) := by
  let n := x.length
  let W := diagQMAVerifier.width n
  have hW_eq : W = 3 * n + 4 := rfl
  let step1 := andPrefixCodes n (2 * n + 1) ++ [(false, 2 * n, [])]
  let step3 := [(false, 3 * n + 3, [3 * n + 1, 3 * n + 2])] ++ swapCodes (3 * n + 3)
  have hcl1 : IsClassical W step1 := by
    rw [IsClassical.append]
    refine ⟨isClassical_andPrefixCodes (by omega) (by omega), fun c hc => ?_⟩
    rw [List.mem_singleton] at hc; subst hc
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  have hcl3 : IsClassical W step3 := by
    rw [IsClassical.append]
    refine ⟨fun c hc => ?_, isClassical_swapCodes (by omega) (by omega)⟩
    rw [List.mem_singleton] at hc; subst hc
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  let X0 : Fin W → Bool := glue (diagQMAVerifier.witnessQubits n) z (inputState W x)
  have hX0_in {i : ℕ} (hi : i < n) : readBit X0 i = x.getD i false := by
    have hnot : ∀ j : Fin n, diagQMAVerifier.witnessQubits n j ≠ ⟨i, by omega⟩ := fun j hj => by
      have := congrArg Fin.val hj
      rw [diagQMAVerifier_witnessQubits_val] at this
      dsimp only at this
      omega
    rw [readBit_of_lt X0 (by omega : i < W)]
    refine (glue_of_not (diagQMAVerifier.witnessQubits n)
      (z : Fin (diagQMAVerifier.witnessLength n) → Bool) (inputState W x) hnot).trans ?_
    rw [← readBit_of_lt (inputState W x) (by omega : i < W), readBit_inputState (by omega)]
  have hX0_wit {j : Fin n} : readBit X0 (n + j.1) = z j := by
    have hemb : (⟨n + j.1, by omega⟩ : Fin W) = diagQMAVerifier.witnessQubits n j :=
      Fin.ext (diagQMAVerifier_witnessQubits_val n j).symm
    rw [readBit_of_lt X0 (by omega : n + j.1 < W), hemb]
    exact glue_apply_emb (diagQMAVerifier.witnessQubits n)
      (z : Fin (diagQMAVerifier.witnessLength n) → Bool) (inputState W x) j
  have hX0_hi {p : ℕ} (hp : 2 * n ≤ p) : readBit X0 p = false := by
    by_cases hpW : p < W
    · have hnot : ∀ j : Fin n, diagQMAVerifier.witnessQubits n j ≠ ⟨p, hpW⟩ := fun j hj => by
        have := congrArg Fin.val hj
        rw [diagQMAVerifier_witnessQubits_val] at this
        dsimp only at this
        omega
      rw [readBit_of_lt X0 hpW]
      refine (glue_of_not (diagQMAVerifier.witnessQubits n)
        (z : Fin (diagQMAVerifier.witnessLength n) → Bool) (inputState W x) hnot).trans ?_
      rw [← readBit_of_lt (inputState W x) hpW, readBit_inputState_of_le (by omega)]
    · exact readBit_of_le X0 (Nat.le_of_not_lt hpW)
  have hrun := readBit_classicalRun_andPrefixCodes (W := W) (n := n) (accBase := 2 * n + 1)
    (by omega) (by omega) X0 (fun j hj => hX0_hi (by omega))
  set X1a := classicalRun (andPrefixCodes n (2 * n + 1)) X0
  set X1 := classicalRun step1 X0
  have hX1_eq : X1 = classicalRun [(false, 2 * n, [])] X1a := by
    dsimp only [X1, step1]; rw [classicalRun_append]
  have hX1_ne {p : ℕ} (hp : p ≠ 2 * n) : readBit X1 p = readBit X1a p := by
    rw [hX1_eq]
    exact readBit_classicalRun_of_forall_ne (fun g hg => by
      rw [List.mem_singleton] at hg; subst hg; exact hp.symm) X1a
  have hX1_wit : ∀ j : Fin n, readBit X1 (n + j.1) = z j := fun j => by
    rw [hX1_ne (by omega), hrun.2 (n + j.1) (Or.inl (by omega)), hX0_wit]
  have hX1_tag : readBit X1 (2 * n) = true := by
    rw [hX1_eq, classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    have hX1a_tag : readBit X1a (2 * n) = false := by
      rw [hrun.2 (2 * n) (Or.inl (by omega)), hX0_hi (by omega)]
    simp [GateCode.target_mk, GateCode.controls_mk, show 2 * n < W by omega, hX1a_tag]
  have hX1_and : readBit X1 (3 * n + 1) = decide (x = List.replicate n true) := by
    rw [hX1_ne (by omega), show (3 * n + 1 : ℕ) = (2 * n + 1) + n by omega, hrun.1]
    congr 1
    apply propext
    constructor
    · intro h
      refine List.ext_getElem (by simp [n]) fun i hi _ => ?_
      have h1 := h i (by simpa [n] using hi)
      rw [hX0_in (by simpa [n] using hi), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at h1
      simpa using h1
    · intro hx i hi
      rw [hX0_in hi, hx, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]
      rfl
  have hX1_ora : readBit X1 (3 * n + 2) = false := by
    rw [hX1_ne (by omega), hrun.2 (3 * n + 2) (Or.inr (by omega)), hX0_hi (by omega)]
  have hX1_out : readBit X1 (3 * n + 3) = false := by
    rw [hX1_ne (by omega), hrun.2 (3 * n + 3) (Or.inr (by omega)), hX0_hi (by omega)]
  have hqs : ((2 * n :: (List.range n).map (n + ·)).map (readBit X1)) = true :: List.ofFn z := by
    rw [List.map_cons, hX1_tag]
    congr 1
    refine List.ext_getElem (by simp [n]) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact hX1_wit ⟨i, hi⟩
  set X2 := Function.update X1 ⟨3 * n + 2, by omega⟩ (O (true :: List.ofFn z))
  set X3 := classicalRun step3 X2
  refine ⟨X3, ?_, ?_⟩
  · unfold diagQMAGates
    rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
      eval_embedClassicalCodes_ket _ hcl1,
      eval_oracleKickbackCodes_ket O (3 * n + 2) (2 * n :: (List.range n).map (n + ·)) (by omega)
        (fun q hq => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hq
          rcases hq with rfl | ⟨j, hj, rfl⟩ <;> omega)
        (List.nodup_cons.mpr ⟨fun h => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at h
          rcases h with h | ⟨j, hj, hEq⟩ <;> omega,
          List.nodup_cons.mpr ⟨fun h => by
            obtain ⟨j, hj, hEq⟩ := List.mem_map.mp h
            rw [List.mem_range] at hj; omega,
            (List.nodup_range).map fun _ _ h => by omega⟩⟩)
        X1 (by rw [← readBit_of_lt X1 (by omega : 3 * n + 2 < W)]; exact hX1_ora),
      hqs, eval_embedClassicalCodes_ket _ hcl3]
  · rw [mem_accepting (by omega : 0 < W), ← readBit_of_lt X3 (by omega : 0 < W)]
    have hX2_a : readBit X2 (3 * n + 1) = decide (x = List.replicate n true) := by
      have hne : (⟨3 * n + 1, by omega⟩ : Fin W) ≠ ⟨3 * n + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; exact absurd this (by dsimp only; omega)
      rw [readBit_of_lt X2 (by omega : 3 * n + 1 < W)]
      dsimp only [X2]
      rw [Function.update_of_ne hne, ← readBit_of_lt X1 (by omega : 3 * n + 1 < W)]
      exact hX1_and
    have hX2_b : readBit X2 (3 * n + 2) = O (true :: List.ofFn z) := by
      rw [readBit_of_lt X2 (by omega : 3 * n + 2 < W)]
      dsimp only [X2]
      rw [Function.update_self]
    have hX2_c : readBit X2 (3 * n + 3) = false := by
      have hne : (⟨3 * n + 3, by omega⟩ : Fin W) ≠ ⟨3 * n + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; exact absurd this (by dsimp only; omega)
      rw [readBit_of_lt X2 (by omega : 3 * n + 3 < W)]
      dsimp only [X2]
      rw [Function.update_of_ne hne, ← readBit_of_lt X1 (by omega : 3 * n + 3 < W)]
      exact hX1_out
    rw [show X3 = classicalRun ([(false, 3 * n + 3, [3 * n + 1, 3 * n + 2])] ++
        swapCodes (3 * n + 3)) X2 from rfl,
      classicalRun_append, readBit_classicalRun_swapCodes (by omega) (by omega : 3 * n + 3 < W),
      classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, show 3 * n + 3 < W by omega, and_self,
      decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, hX2_c, hX2_a, hX2_b,
      Bool.false_xor, Bool.and_eq_true, decide_eq_true_eq, n]

private theorem diagQMAVerifier_acceptProb_eq_zero (O : ClassicalOracle) (x : List Bool)
    (ψ : Qubits (diagQMAVerifier.witnessLength x.length))
    (h : x ≠ List.replicate x.length true ∨
      ∀ z : Fin x.length → Bool, O (true :: List.ofFn z) = false) :
    diagQMAVerifier.acceptProb (classicalPhaseOracle O) x ψ = 0 := by
  let n := x.length
  let W := diagQMAVerifier.width n
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq]
  change measureProb ((ofOracleCodes W (classicalPhaseOracle O) (diagQMAGates n)).eval
    (embedState (diagQMAVerifier.witnessQubits n) (inputState W x) ψ)) (accepting W) = 0
  rw [embedState_eq_sum, map_sum, measureProb]
  simp_rw [map_smul]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_zero ?_, norm_zero, zero_pow two_ne_zero]
  intro z _
  obtain ⟨X3, hX3_eval, hX3_mem⟩ := diagQMAVerifier_eval_ket O x z
  rw [WithLp.ofLp_smul, Pi.smul_apply, hX3_eval, smul_eq_mul]
  have hnout : X3 ∉ accepting W := by
    rw [hX3_mem]
    rcases h with hnx | hno
    · exact fun ⟨hx, _⟩ => hnx hx
    · exact fun ⟨_, ho⟩ => Bool.false_ne_true ((hno z).symm.trans ho)
  have hne : X3 ≠ y := fun heq => hnout (heq ▸ hy)
  simp [ket_apply, hne.symm]

private theorem diagQMAVerifier_acceptProb_eq_sq (O : ClassicalOracle) (x : List Bool)
    (hx : x = List.replicate x.length true) (z₀ : Fin x.length → Bool)
    (hO : ∀ z : Fin x.length → Bool, O (true :: List.ofFn z) = decide (z = z₀))
    (ψ : Qubits (diagQMAVerifier.witnessLength x.length)) :
    diagQMAVerifier.acceptProb (classicalPhaseOracle O) x ψ = ‖ψ.ofLp z₀‖ ^ 2 := by
  let n := x.length
  let W := diagQMAVerifier.width n
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq]
  change measureProb ((ofOracleCodes W (classicalPhaseOracle O) (diagQMAGates n)).eval
    (embedState (diagQMAVerifier.witnessQubits n) (inputState W x) ψ)) (accepting W) =
    ‖ψ.ofLp z₀‖ ^ 2
  rw [embedState_eq_sum, map_sum, measureProb]
  simp_rw [map_smul]
  choose X3 hX3_eval hX3_mem using diagQMAVerifier_eval_ket O x
  have hin : X3 z₀ ∈ accepting W := (hX3_mem z₀).mpr ⟨hx, by simp [hO]⟩
  have hout : ∀ z ≠ z₀, X3 z ∉ accepting W := fun z hz hmem =>
    hz (by simpa [hO] using ((hX3_mem z).mp hmem).2)
  have hterm (y : Fin W → Bool) (hy : y ∈ accepting W) :
      ‖(∑ z : Fin n → Bool, ψ.ofLp z •
        (ofOracleCodes W (classicalPhaseOracle O) (diagQMAGates n)).eval
          (ket (glue (diagQMAVerifier.witnessQubits n) z (inputState W x)))).ofLp y‖ ^ 2 =
        if y = X3 z₀ then ‖ψ.ofLp z₀‖ ^ 2 else 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single z₀]
    · rw [WithLp.ofLp_smul, Pi.smul_apply, hX3_eval z₀, smul_eq_mul, ket_apply]
      by_cases hy0 : y = X3 z₀
      · subst hy0; simp
      · simp [hy0]
    · intro z _ hzne
      rw [WithLp.ofLp_smul, Pi.smul_apply, hX3_eval z, smul_eq_mul, ket_apply]
      have hne : X3 z ≠ y := fun heq => hout z hzne (heq ▸ hy)
      simp [hne.symm]
    · intro hz0; exact absurd (Finset.mem_univ _) hz0
  calc ∑ y ∈ accepting W,
      ‖(∑ z : Fin n → Bool, ψ.ofLp z •
        (ofOracleCodes W (classicalPhaseOracle O) (diagQMAGates n)).eval
          (ket (glue (diagQMAVerifier.witnessQubits n) z (inputState W x)))).ofLp y‖ ^ 2
      = ∑ y ∈ accepting W, if y = X3 z₀ then ‖ψ.ofLp z₀‖ ^ 2 else 0 :=
        Finset.sum_congr rfl hterm
    _ = ‖ψ.ofLp z₀‖ ^ 2 := by
        rw [Finset.sum_ite_eq', ite_eq_left hin]

private def diagQMALang (b : ℕ → Bool) : Set (List Bool) :=
  {x | 2 ≤ x.length ∧ x = List.replicate x.length true ∧ b x.length = true}

private theorem diagQMALang_mem_QMA (b : ℕ → Bool) (s : ∀ m, Fin m → Bool)
    (t : ∀ m, Fin 4 → (Fin m → Bool)) (ht_inj : ∀ n, 2 ≤ n → Function.Injective (t n))
    (_hb0 : b 0 = false) (_hb1 : b 1 = false) :
    diagQMALang b ∈ QMAWithDistOracle (diagQMADO b s t) := by
  let D := diagQMADO b s t
  refine ⟨diagQMAVerifier, fun x hx => ?_, fun x hx ψ hψ => ?_⟩
  · simp only [PromiseProblem.yes_ofSet, diagQMALang, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨hn2, hx_rep, hbn⟩
    refine ⟨ket (s x.length), norm_ket (s x.length), ?_⟩
    have hconst : ∀ r, diagQMAVerifier.acceptProb (classicalPhaseOracle (D.oracle r)) x
        (ket (s x.length)) = 1 := fun r => by
      have hO : ∀ z : Fin x.length → Bool,
          D.oracle r (true :: List.ofFn z) = decide (z = s x.length) := fun z => by
        simp only [D, diagQMADO]
        generalize hlen : (List.ofFn z).length = m
        have hm : m = x.length := hlen.symm.trans List.length_ofFn
        subst hm
        simp [hn2, hbn, Function.Injective.eq_iff List.ofFn_injective]
      rw [diagQMAVerifier_acceptProb_eq_sq _ x hx_rep (s x.length) hO]
      change ‖(ket (s x.length)).ofLp (s x.length)‖ ^ 2 = 1
      simp [ket_apply]
    rw [DistributionalOracle.verifierAcceptProb_eq_expectUpTo,
      DistributionalOracle.expectUpTo_eq_div,
      Finset.sum_congr rfl fun r _ => hconst (D.extendPrefix _ r)]
    have hpos : (0 : ℝ) <
        (Fintype.card (∀ m : Fin (diagQMAVerifier.width x.length + 1),
          Fin (D.indexBits m.1) → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hpos.ne']
    norm_num
  · simp only [PromiseProblem.no_ofSet, Set.mem_compl_iff, diagQMALang,
      Set.mem_ofPred_eq] at hx
    have hx' : ¬(2 ≤ x.length ∧ x = List.replicate x.length true ∧ b x.length = true) := hx
    rw [not_and, not_and] at hx'
    by_cases hn2 : 2 ≤ x.length
    · by_cases hx_rep : x = List.replicate x.length true
      · have hbn : b x.length = false := Bool.eq_false_iff.mpr (hx' hn2 hx_rep)
        rw [DistributionalOracle.verifierAcceptProb_eq_expectUpTo]
        rw [expectUpTo_split_coord D (diagQMAVerifier.width x.length) x.length
          (diagQMAVerifier.le_width x.length)]
        have hinner (u : Fin (D.indexBits x.length) → Bool) :
            D.expectUpTo (diagQMAVerifier.width x.length)
              (fun r => diagQMAVerifier.acceptProb
                (classicalPhaseOracle (D.oracle (Function.update r x.length u))) x ψ) =
              ‖ψ.ofLp (t x.length (idx2 u))‖ ^ 2 := by
          have hconst : ∀ r, diagQMAVerifier.acceptProb
              (classicalPhaseOracle (D.oracle (Function.update r x.length u))) x ψ =
              ‖ψ.ofLp (t x.length (idx2 u))‖ ^ 2 := fun r => by
            have hO : ∀ z : Fin x.length → Bool,
                D.oracle (Function.update r x.length u) (true :: List.ofFn z) =
                  decide (z = t x.length (idx2 u)) := fun z => by
              have hup : Function.update r x.length u x.length = u := Function.update_self _ _ _
              have hOracle : ∀ f : (∀ a, Fin (D.indexBits a) → Bool),
                  D.oracle f (true :: List.ofFn z) =
                    decide (z = t x.length (idx2 (f x.length))) :=
                fun f => by
                  simp only [D, diagQMADO]
                  generalize hlen : (List.ofFn z).length = m
                  have hm : m = x.length := hlen.symm.trans List.length_ofFn
                  subst hm
                  simp only [hn2, hbn, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, List.ofFn_inj]
              rw [hOracle, hup]
            exact diagQMAVerifier_acceptProb_eq_sq _ x hx_rep (t x.length (idx2 u)) hO ψ
          rw [DistributionalOracle.expectUpTo_eq_div,
            Finset.sum_congr rfl fun r _ => hconst (D.extendPrefix _ r)]
          have hpos : (0 : ℝ) <
              (Fintype.card (∀ m : Fin (diagQMAVerifier.width x.length + 1),
                Fin (D.indexBits m.1) → Bool) : ℝ) := by
            exact_mod_cast Fintype.card_pos
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
        have hcard2 : (Fintype.card (Fin (D.indexBits x.length) → Bool) : ℝ) = 4 := by
          simp [D, diagQMADO, Fintype.card_bool, Fintype.card_fin]
        rw [Finset.sum_congr rfl fun u _ => hinner u, hcard2]
        have hinj : Function.Injective (fun u : Fin 2 → Bool => t x.length (idx2 u)) :=
          (ht_inj x.length hn2).comp idx2_injective
        have hsum_le : (∑ u : Fin 2 → Bool, ‖ψ.ofLp (t x.length (idx2 u))‖ ^ 2) ≤ 1 := by
          have h1 : (∑ u : Fin 2 → Bool, ‖ψ.ofLp (t x.length (idx2 u))‖ ^ 2) =
              ∑ z ∈ Finset.univ.image (fun u : Fin 2 → Bool => t x.length (idx2 u)),
                ‖ψ.ofLp z‖ ^ 2 :=
            (Finset.sum_image (f := fun z : Fin x.length → Bool => ‖ψ.ofLp z‖ ^ 2)
              fun u₁ _ u₂ _ h => hinj h).symm
          have h2 : ∑ z ∈ Finset.univ.image (fun u : Fin 2 → Bool => t x.length (idx2 u)),
                ‖ψ.ofLp z‖ ^ 2 ≤ ∑ z : Fin x.length → Bool, ‖ψ.ofLp z‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          have h3 : (∑ z : Fin x.length → Bool, ‖ψ.ofLp z‖ ^ 2) = 1 :=
            (EuclideanSpace.norm_sq_eq ψ).symm.trans (by rw [hψ, one_pow])
          linarith
        change (∑ u : Fin 2 → Bool, ‖ψ.ofLp (t x.length (idx2 u))‖ ^ 2) / 4 ≤ _
        linarith
      · have hconst : ∀ r, diagQMAVerifier.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ = 0 :=
          fun r => diagQMAVerifier_acceptProb_eq_zero _ x ψ (Or.inl hx_rep)
        rw [DistributionalOracle.verifierAcceptProb_eq_expectUpTo,
          DistributionalOracle.expectUpTo_eq_div,
          Finset.sum_congr rfl fun r _ => hconst (D.extendPrefix _ r),
          Finset.sum_const_zero, zero_div]
        norm_num
    · have hconst : ∀ r, diagQMAVerifier.acceptProb (classicalPhaseOracle (D.oracle r)) x ψ = 0 :=
        fun r => diagQMAVerifier_acceptProb_eq_zero _ x ψ (Or.inr fun z => by
          simp [D, diagQMADO, hn2])
      rw [DistributionalOracle.verifierAcceptProb_eq_expectUpTo,
        DistributionalOracle.expectUpTo_eq_div,
        Finset.sum_congr rfl fun r _ => hconst (D.extendPrefix _ r),
        Finset.sum_const_zero, zero_div]
      norm_num

private def shiftT (n : ℕ) (k u : Fin 4) : Fin n → Bool :=
  defaultT n (u + k)

private theorem shiftT_inj {n : ℕ} (hn : 2 ≤ n) (k : Fin 4) :
    Function.Injective (shiftT n k) := fun u₁ u₂ h => by
  have := defaultT_inj hn h
  exact add_right_cancel this

private structure QMAvsPQPStage where
  cutoff : ℕ
  hcut2 : 2 ≤ cutoff
  b : ℕ → Bool
  s : ∀ m, Fin m → Bool
  t : ∀ m, Fin 4 → (Fin m → Bool)
  ht_inj : ∀ m, 2 ≤ m → Function.Injective (t m)
  falseAbove : ∀ m, cutoff ≤ m → b m = false

private noncomputable def qmaVsPqpNextStage (st : QMAvsPQPStage) (q : Polynomial ℕ)
    (C : UniformUnitaryOracleCircuitFamily) : QMAvsPQPStage :=
  let n := st.cutoff
  let b1 := Function.update st.b n true
  let pBar := fun str : Fin n → Bool =>
    (diagQMADO b1 (Function.update st.s n str) st.t).circuitAcceptProb C (List.replicate n true)
  if hbr : ∃ str : Fin n → Bool, pBar str < (1 : ℝ) / 2 + 1 / 2 ^ (q.eval n) then
    { cutoff := max (n + 1) (C.width n + 1)
      hcut2 := le_trans st.hcut2 (by omega)
      b := b1
      s := Function.update st.s n hbr.choose
      t := st.t
      ht_inj := st.ht_inj
      falseAbove := fun m hm => by
        dsimp only [b1]
        rw [Function.update_of_ne (by omega : m ≠ n)]
        exact st.falseAbove m (by omega) }
  else
    let qBar := fun k : Fin 4 =>
      (diagQMADO st.b st.s (Function.update st.t n (shiftT n k))).circuitAcceptProb C
        (List.replicate n true)
    { cutoff := max (n + 1) (C.width n + 1)
      hcut2 := le_trans st.hcut2 (by omega)
      b := st.b
      s := st.s
      t := if hk : ∃ k : Fin 4, (1 : ℝ) / 2 < qBar k then
          Function.update st.t n (shiftT n hk.choose)
        else st.t
      ht_inj := fun m hm => by
        split_ifs
        · by_cases hmn : m = n
          · subst hmn; simpa using shiftT_inj hm _
          · rw [Function.update_of_ne hmn]; exact st.ht_inj m hm
        · exact st.ht_inj m hm
      falseAbove := fun m hm => st.falseAbove m (by omega) }

private theorem qmaVsPqpNextStage_cutoff (st : QMAvsPQPStage) (q : Polynomial ℕ)
    (C : UniformUnitaryOracleCircuitFamily) :
    (qmaVsPqpNextStage st q C).cutoff = max (st.cutoff + 1) (C.width st.cutoff + 1) := by
  dsimp only [qmaVsPqpNextStage]
  split_ifs <;> rfl

private theorem qmaVsPqpNextStage_b_ne (st : QMAvsPQPStage) (q : Polynomial ℕ)
    (C : UniformUnitaryOracleCircuitFamily) {m : ℕ} (hm : m ≠ st.cutoff) :
    (qmaVsPqpNextStage st q C).b m = st.b m := by
  dsimp only [qmaVsPqpNextStage]
  split_ifs
  · exact Function.update_of_ne hm true st.b
  · rfl
  · rfl

private theorem qmaVsPqpNextStage_s_ne (st : QMAvsPQPStage) (q : Polynomial ℕ)
    (C : UniformUnitaryOracleCircuitFamily) {m : ℕ} (hm : m ≠ st.cutoff) :
    (qmaVsPqpNextStage st q C).s m = st.s m := by
  dsimp only [qmaVsPqpNextStage]
  split_ifs
  · exact Function.update_of_ne hm _ st.s
  · rfl
  · rfl

private theorem qmaVsPqpNextStage_t_ne (st : QMAvsPQPStage) (q : Polynomial ℕ)
    (C : UniformUnitaryOracleCircuitFamily) {m : ℕ} (hm : m ≠ st.cutoff) :
    (qmaVsPqpNextStage st q C).t m = st.t m := by
  dsimp only [qmaVsPqpNextStage]
  split_ifs
  · rfl
  · exact Function.update_of_ne hm _ st.t
  · rfl

private theorem qmaVsPqpNextStage_no_branch (st : QMAvsPQPStage) (q : Polynomial ℕ)
    (C : UniformUnitaryOracleCircuitFamily)
    (hno : ¬∃ str : Fin st.cutoff → Bool,
      (diagQMADO (Function.update st.b st.cutoff true)
        (Function.update st.s st.cutoff str) st.t).circuitAcceptProb C
          (List.replicate st.cutoff true) < (1 : ℝ) / 2 + 1 / 2 ^ (q.eval st.cutoff))
    (hex : ∃ k : Fin 4, (1 : ℝ) / 2 <
      (diagQMADO st.b st.s (Function.update st.t st.cutoff (shiftT st.cutoff k))).circuitAcceptProb
        C (List.replicate st.cutoff true)) :
    ∃ k : Fin 4,
      (qmaVsPqpNextStage st q C).b st.cutoff = false ∧
      (qmaVsPqpNextStage st q C).t st.cutoff = shiftT st.cutoff k ∧
      (1 : ℝ) / 2 <
        (diagQMADO st.b st.s
          (Function.update st.t st.cutoff (shiftT st.cutoff k))).circuitAcceptProb C
            (List.replicate st.cutoff true) := by
  dsimp only [qmaVsPqpNextStage]
  rw [dite_eq_right hno]
  exact ⟨hex.choose, st.falseAbove st.cutoff le_rfl,
    by simp only [dite_eq_left hex, Function.update_self], hex.choose_spec⟩

private theorem expectUpTo_diagQMADO_split_coord {b : ℕ → Bool} {s : ∀ m, Fin m → Bool}
    {t : ∀ m, Fin 4 → (Fin m → Bool)} (M n : ℕ) (hn : n ≤ M)
    (f : (∀ m, Fin ((diagQMADO b s t).indexBits m) → Bool) → ℝ) :
    (diagQMADO b s t).expectUpTo M f =
      (∑ u : Fin 2 → Bool,
        (diagQMADO b s t).expectUpTo M fun r => f (Function.update r n u)) / 4 := by
  rw [expectUpTo_split_coord (diagQMADO b s t) M n hn f]
  have hc : (Fintype.card (Fin ((diagQMADO b s t).indexBits n) → Bool) : ℝ) = 4 := by
    simp [diagQMADO, Fintype.card_bool, Fintype.card_fin]
  rw [hc]
  rfl

private theorem diagQMADO_agree_circuitAcceptProb_eq
    {b₁ b₂ : ℕ → Bool} {s₁ s₂ : ∀ m, Fin m → Bool} {t₁ t₂ : ∀ m, Fin 4 → (Fin m → Bool)}
    (C : UniformUnitaryOracleCircuitFamily) (n : ℕ)
    (hagree : ∀ m ≤ C.width n, b₁ m = b₂ m ∧ s₁ m = s₂ m ∧ t₁ m = t₂ m) :
    (diagQMADO b₁ s₁ t₁).circuitAcceptProb C (List.replicate n true) =
      (diagQMADO b₂ s₂ t₂).circuitAcceptProb C (List.replicate n true) := by
  let x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo,
    DistributionalOracle.circuitAcceptProb_eq_expectUpTo, hx_len]
  refine expectUpTo_diagQMADO_congr (C.width n) fun r =>
    circuit_acceptProb_congr C x fun m hm =>
      classicalPhaseOracle_eq_of_oracle_eq fun q' hq' => ?_
  rw [hx_len] at hm
  rcases q' with _ | ⟨b0, w⟩
  · rfl
  · cases b0
    · rcases w with _ | ⟨b1', rest⟩
      · rfl
      · cases b1' <;> rfl
    · dsimp only [diagQMADO]
      by_cases h2 : 2 ≤ w.length
      · rw [dite_eq_left h2, dite_eq_left h2]
        have hw_le : w.length ≤ C.width n := by
          have : (true :: w).length = w.length + 1 := rfl
          omega
        obtain ⟨hb, hs, ht⟩ := hagree w.length hw_le
        rw [hb, hs, ht]
      · rw [dite_eq_right h2, dite_eq_right h2]

private theorem diagQMADO_shiftT_oracle_eq
    {b : ℕ → Bool} {s : ∀ m, Fin m → Bool} {t : ∀ m, Fin 4 → (Fin m → Bool)}
    {n : ℕ} (hb : b n = false) (k' : Fin 4) (u : Fin 2 → Bool)
    (r : ℕ → Fin 2 → Bool) (q' : List Bool) :
    (diagQMADO b s (Function.update t n (shiftT n k'))).oracle (Function.update r n u) q' =
      (diagQMADO (Function.update b n true)
        (Function.update s n (shiftT n k' (idx2 u))) t).oracle (Function.update r n u) q' := by
  rcases q' with _ | ⟨b0, w⟩
  · rfl
  · cases b0
    · rcases w with _ | ⟨b1', rest⟩
      · rfl
      · cases b1' <;> rfl
    · dsimp only [diagQMADO]
      by_cases h2 : 2 ≤ w.length
      · rw [dite_eq_left h2, dite_eq_left h2]
        by_cases hmn : w.length = n
        · rcases hmn with rfl
          rw [hb, Function.update_self, Function.update_self, Function.update_self,
            Function.update_self]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [Function.update_of_ne hmn, Function.update_of_ne hmn,
            Function.update_of_ne hmn, Function.update_of_ne hmn]
      · rw [dite_eq_right h2, dite_eq_right h2]

private theorem qmaVsPqp_cyclic_shift_avg
    (b : ℕ → Bool) (s : ∀ m, Fin m → Bool) (t : ∀ m, Fin 4 → (Fin m → Bool))
    (n : ℕ) (hb : b n = false)
    (q : Polynomial ℕ) (C : UniformUnitaryOracleCircuitFamily)
    (hbr : ∀ str : Fin n → Bool,
      (1 : ℝ) / 2 + 1 / 2 ^ (q.eval n) ≤
        (diagQMADO (Function.update b n true) (Function.update s n str) t).circuitAcceptProb C
          (List.replicate n true)) :
    ∃ k' : Fin 4, (1 : ℝ) / 2 <
      (diagQMADO b s (Function.update t n (shiftT n k'))).circuitAcceptProb C
        (List.replicate n true) := by
  let x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  let b1 := Function.update b n true
  let pBar (str : Fin n → Bool) : ℝ :=
    (diagQMADO b1 (Function.update s n str) t).circuitAcceptProb C x
  let qBar (k' : Fin 4) : ℝ :=
    (diagQMADO b s (Function.update t n (shiftT n k'))).circuitAcceptProb C x
  let P (u : Fin 2 → Bool) (z : Fin n → Bool) : ℝ :=
    (diagQMADO b1 (Function.update s n z) t).expectUpTo (C.width n) fun r =>
      C.acceptProb (classicalPhaseOracle
        ((diagQMADO b1 (Function.update s n z) t).oracle (Function.update r n u))) x
  have hpBar_eq (z : Fin n → Bool) : pBar z = (∑ u : Fin 2 → Bool, P u z) / 4 := by
    dsimp only [pBar, P]
    rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo, hx_len]
    exact expectUpTo_diagQMADO_split_coord (C.width n) n (C.le_width n) _
  have hqBar_eq (k' : Fin 4) :
      qBar k' = (∑ u : Fin 2 → Bool, P u (shiftT n k' (idx2 u))) / 4 := by
    dsimp only [qBar, P]
    rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo, hx_len,
      expectUpTo_diagQMADO_split_coord (C.width n) n (C.le_width n)]
    refine congrArg (fun z : ℝ => z / 4) (Finset.sum_congr rfl fun u _ => ?_)
    refine expectUpTo_diagQMADO_congr (C.width n) fun r =>
      circuit_acceptProb_congr C x fun m hm =>
        classicalPhaseOracle_eq_of_oracle_eq fun q' _ =>
          diagQMADO_shiftT_oracle_eq hb k' u r q'
  have hsum_qBar : ∑ k' : Fin 4, qBar k' = ∑ i : Fin 4, pBar (defaultT n i) := by
    have h1 : ∑ k' : Fin 4, qBar k' =
        (∑ k' : Fin 4, ∑ u : Fin 2 → Bool, P u (shiftT n k' (idx2 u))) / 4 := by
      simp_rw [hqBar_eq]; rw [← Finset.sum_div]
    have h2 : ∑ i : Fin 4, pBar (defaultT n i) =
        (∑ i : Fin 4, ∑ u : Fin 2 → Bool, P u (defaultT n i)) / 4 := by
      simp_rw [hpBar_eq]; rw [← Finset.sum_div]
    rw [h1, h2]
    refine congrArg (fun z : ℝ => z / 4) ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    refine Fintype.sum_equiv (Equiv.addLeft (idx2 u)) _ _ fun k' => ?_
    change P u (defaultT n (idx2 u + k')) = P u (defaultT n (idx2 u + k'))
    rfl
  have hpos_q : (0 : ℝ) < 1 / 2 ^ (q.eval n) := by positivity
  have hsum_gt : (2 : ℝ) < ∑ k' : Fin 4, qBar k' := by
    rw [hsum_qBar]
    calc (2 : ℝ) = ∑ _i : Fin 4, ((1 : ℝ) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ < ∑ i : Fin 4, pBar (defaultT n i) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            lt_of_lt_of_le (by linarith only [hpos_q]) (hbr (defaultT n i))
  by_contra! hle
  have hle4 : ∑ k' : Fin 4, qBar k' ≤ (2 : ℝ) := by
    calc ∑ k' : Fin 4, qBar k' ≤ ∑ _k' : Fin 4, ((1 : ℝ) / 2) :=
          Finset.sum_le_sum fun k' _ => hle k'
      _ = 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  linarith only [hsum_gt, hle4]

/-- **Section 5.1 disproof (`QMA^D ⊄ PQP^D`, `quantum_oracle.tex:413`)**:
under the paper's draw-averaged distributional definitions (`QMAWithDistOracle` and
`PQPWithDistOracle`), the Section 5.1 prose inclusion `QMA^D ⊆ PQP^D` is false: there exists a
non-degenerate distributional oracle `D` (with `2` random index bits per level) and a unary
language `L ∈ QMAWithDistOracle D` that does not belong to `PQPWithDistOracle D`. -/
theorem exists_distributionalOracle_QMA_not_subset_PQP :
    ∃ D : DistributionalOracle,
      ¬(QMAWithDistOracle D ⊆ PQPWithDistOracle D) ∧
      ¬(PromiseQMAWithDistOracle D ⊆ PromisePQPWithDistOracle D) := by
  classical
  have : Countable UniformUnitaryOracleCircuitFamily :=
    countable_uniformUnitaryOracleCircuitFamily
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  let Pair := Polynomial ℕ × UniformUnitaryOracleCircuitFamily
  have : Countable Pair := inferInstance
  have : Nonempty Pair := ⟨(0, diagQMAVerifier.toUniformUnitaryOracleCircuitFamily)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Pair
  let initStage : QMAvsPQPStage :=
    { cutoff := 2
      hcut2 := le_rfl
      b := fun _ => false
      s := fun _ _ => false
      t := defaultT
      ht_inj := fun _ hn => defaultT_inj hn
      falseAbove := fun _ _ => rfl }
  let stages : ℕ → QMAvsPQPStage := Nat.rec initStage fun k st =>
    qmaVsPqpNextStage st (enum k).1 (enum k).2
  have hmono_cut (k : ℕ) : (stages k).cutoff < (stages (k + 1)).cutoff := by
    change (stages k).cutoff < (qmaVsPqpNextStage (stages k) (enum k).1 (enum k).2).cutoff
    rw [qmaVsPqpNextStage_cutoff]
    omega
  have hcut_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (stages k₁).cutoff ≤ (stages k₂).cutoff := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono_cut _).le
  have hstab : ∀ k₁ k₂ m, k₁ ≤ k₂ → m < (stages k₁).cutoff →
      (stages k₂).b m = (stages k₁).b m ∧
      (stages k₂).s m = (stages k₁).s m ∧
      (stages k₂).t m = (stages k₁).t m := by
    intro k₁ k₂ m hle hm
    induction hle with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | @step k₂ hle ih =>
      have hm2 : m < (stages k₂).cutoff := lt_of_lt_of_le hm (hcut_le hle)
      have hne : m ≠ (stages k₂).cutoff := hm2.ne
      change (qmaVsPqpNextStage (stages k₂) (enum k₂).1 (enum k₂).2).b m = _ ∧
        (qmaVsPqpNextStage (stages k₂) (enum k₂).1 (enum k₂).2).s m = _ ∧
        (qmaVsPqpNextStage (stages k₂) (enum k₂).1 (enum k₂).2).t m = _
      rw [qmaVsPqpNextStage_b_ne _ _ _ hne, qmaVsPqpNextStage_s_ne _ _ _ hne,
        qmaVsPqpNextStage_t_ne _ _ _ hne]
      exact ih
  let bInf : ℕ → Bool := fun m => (stages (m + 1)).b m
  let sInf : ∀ m, Fin m → Bool := fun m => (stages (m + 1)).s m
  let tInf : ∀ m, Fin 4 → (Fin m → Bool) := fun m => (stages (m + 1)).t m
  have hcut_ge_add (k : ℕ) : k + 2 ≤ (stages k).cutoff := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono_cut k))
  have hagree : ∀ k m, m < (stages k).cutoff →
      bInf m = (stages k).b m ∧ sInf m = (stages k).s m ∧ tInf m = (stages k).t m := by
    intro k m hm
    rcases le_or_gt (m + 1) k with hk | hk
    · have := hstab (m + 1) k m hk (lt_of_lt_of_le (by omega) (hcut_ge_add (m + 1)))
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    · exact hstab k (m + 1) m (Nat.le_of_lt hk) hm
  have htInf_inj : ∀ n, 2 ≤ n → Function.Injective (tInf n) := fun n hn =>
    (stages (n + 1)).ht_inj n hn
  have hb0 : bInf 0 = false := by
    have h0 := (hagree 0 0 (by simp [stages, initStage])).1
    simpa [stages, initStage] using h0
  have hb1 : bInf 1 = false := by
    have h1 := (hagree 0 1 (by simp [stages, initStage])).1
    simpa [stages, initStage] using h1
  let D : DistributionalOracle := diagQMADO bInf sInf tInf
  have hnot_sub : ¬(QMAWithDistOracle D ⊆ PQPWithDistOracle D) := by
    intro hsub
    have hqma : diagQMALang bInf ∈ QMAWithDistOracle D :=
      diagQMALang_mem_QMA bInf sInf tInf htInf_inj hb0 hb1
    obtain ⟨q, C, hyes, hno⟩ := hsub hqma
    obtain ⟨k, hk⟩ := henum (q, C)
    let st := stages k
    let n := st.cutoff
    have hn2 : 2 ≤ n := st.hcut2
    have hnext_cut : C.width n < (stages (k + 1)).cutoff := by
      change C.width n < (qmaVsPqpNextStage st (enum k).1 (enum k).2).cutoff
      rw [qmaVsPqpNextStage_cutoff, hk]
      dsimp only [n]
      omega
    have hstep_agree : ∀ m ≤ C.width n, m ≠ n →
        bInf m = st.b m ∧ sInf m = st.s m ∧ tInf m = st.t m := by
      intro m hm hne
      rcases lt_or_ge m n with hlt | hge
      · exact hagree k m hlt
      · have hm_lt : m < (stages (k + 1)).cutoff := lt_of_le_of_lt hm hnext_cut
        have hst1 := hagree (k + 1) m hm_lt
        have hnxt : (stages (k + 1)).b m = st.b m ∧ (stages (k + 1)).s m = st.s m ∧
            (stages (k + 1)).t m = st.t m := by
          change (qmaVsPqpNextStage st (enum k).1 (enum k).2).b m = st.b m ∧
            (qmaVsPqpNextStage st (enum k).1 (enum k).2).s m = st.s m ∧
            (qmaVsPqpNextStage st (enum k).1 (enum k).2).t m = st.t m
          rw [qmaVsPqpNextStage_b_ne _ _ _ hne, qmaVsPqpNextStage_s_ne _ _ _ hne,
            qmaVsPqpNextStage_t_ne _ _ _ hne]
          exact ⟨rfl, rfl, rfl⟩
        exact ⟨hst1.1.trans hnxt.1, hst1.2.1.trans hnxt.2.1, hst1.2.2.trans hnxt.2.2⟩
    let b1 := Function.update st.b n true
    let pBar (str : Fin n → Bool) : ℝ :=
      (diagQMADO b1 (Function.update st.s n str) st.t).circuitAcceptProb C (List.replicate n true)
    let x := List.replicate n true
    have hx_len : x.length = n := List.length_replicate
    by_cases hbr : ∃ str : Fin n → Bool, pBar str < (1 : ℝ) / 2 + 1 / 2 ^ (q.eval n)
    · have hst1_n : bInf n = true ∧ sInf n = hbr.choose := by
        have hm_lt : n < (stages (k + 1)).cutoff := lt_of_le_of_lt (C.le_width n) hnext_cut
        have h := hagree (k + 1) n hm_lt
        have hnxt : (stages (k + 1)).b n = true ∧ (stages (k + 1)).s n = hbr.choose := by
          change (qmaVsPqpNextStage st (enum k).1 (enum k).2).b n = true ∧
            (qmaVsPqpNextStage st (enum k).1 (enum k).2).s n = hbr.choose
          rw [hk]
          dsimp only [qmaVsPqpNextStage]
          rw [dite_eq_left hbr]
          exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
        exact ⟨h.1.trans hnxt.1, h.2.1.trans hnxt.2⟩
      have hx_mem : x ∈ (PromiseProblem.ofSet (diagQMALang bInf)).yes := by
        simp [diagQMALang, x, hn2, hst1_n.1]
      have hyes_x := hyes x hx_mem
      rw [hx_len] at hyes_x
      have hcirc_eq : D.circuitAcceptProb C x = pBar hbr.choose := by
        refine diagQMADO_agree_circuitAcceptProb_eq C n fun m hm => ?_
        by_cases hmn : m = n
        · subst hmn
          exact ⟨by rw [hst1_n.1]; dsimp only [b1]; exact (Function.update_self n true st.b).symm,
            by rw [hst1_n.2]; exact (Function.update_self n hbr.choose st.s).symm,
            (hagree (k + 1) n (lt_of_le_of_lt (C.le_width n) hnext_cut)).2.2.trans (by
              change (qmaVsPqpNextStage st (enum k).1 (enum k).2).t n = st.t n
              rw [hk]; dsimp only [qmaVsPqpNextStage]; rw [dite_eq_left hbr])⟩
        · have hs := hstep_agree m hm hmn
          exact ⟨hs.1.trans (Function.update_of_ne hmn _ _).symm,
            hs.2.1.trans (Function.update_of_ne hmn _ _).symm, hs.2.2⟩
      rw [hcirc_eq] at hyes_x
      linarith only [hyes_x, hbr.choose_spec]
    · push Not at hbr
      have hex_k := qmaVsPqp_cyclic_shift_avg st.b st.s st.t n (st.falseAbove n le_rfl) q C hbr
      have hno' : ¬∃ str : Fin st.cutoff → Bool,
          (diagQMADO (Function.update st.b st.cutoff true)
            (Function.update st.s st.cutoff str) st.t).circuitAcceptProb C
              (List.replicate st.cutoff true) < (1 : ℝ) / 2 + 1 / 2 ^ (q.eval st.cutoff) :=
        not_exists.mpr fun str => not_lt.mpr (hbr str)
      obtain ⟨k', hnxt_b, hnxt_t, hk'_spec⟩ := qmaVsPqpNextStage_no_branch st q C hno' hex_k
      have hst1_n : bInf n = false ∧ tInf n = shiftT n k' := by
        have hm_lt : n < (stages (k + 1)).cutoff := lt_of_le_of_lt (C.le_width n) hnext_cut
        have h := hagree (k + 1) n hm_lt
        have hnxt : (stages (k + 1)).b n = false ∧ (stages (k + 1)).t n = shiftT n k' := by
          change (qmaVsPqpNextStage st (enum k).1 (enum k).2).b n = false ∧
            (qmaVsPqpNextStage st (enum k).1 (enum k).2).t n = shiftT n k'
          rw [hk]
          exact ⟨hnxt_b, hnxt_t⟩
        exact ⟨h.1.trans hnxt.1, h.2.2.trans hnxt.2⟩
      have hx_mem : x ∈ (PromiseProblem.ofSet (diagQMALang bInf)).no := by
        simp [diagQMALang, x, hst1_n.1]
      have hno_x := hno x hx_mem
      have hcirc_eq : D.circuitAcceptProb C x =
          (diagQMADO st.b st.s (Function.update st.t n (shiftT n k'))).circuitAcceptProb C x := by
        refine diagQMADO_agree_circuitAcceptProb_eq C n fun m hm => ?_
        by_cases hmn : m = n
        · subst hmn
          refine ⟨by rw [hst1_n.1, st.falseAbove n le_rfl], ?_,
            by rw [hst1_n.2]; exact (Function.update_self n (shiftT n k') st.t).symm⟩
          have hs := (hagree (k + 1) n (lt_of_le_of_lt (C.le_width n) hnext_cut)).2.1
          refine hs.trans ?_
          change (qmaVsPqpNextStage st (enum k).1 (enum k).2).s n = st.s n
          rw [hk]; dsimp only [qmaVsPqpNextStage]; rw [dite_eq_right hno']
        · have hs := hstep_agree m hm hmn
          exact ⟨hs.1, hs.2.1, hs.2.2.trans (Function.update_of_ne hmn _ _).symm⟩
      have hge_half : (1 : ℝ) / 2 < D.circuitAcceptProb C x := by
        rw [hcirc_eq]
        exact hk'_spec
      linarith only [hno_x, hge_half]
  exact ⟨D, hnot_sub, fun hsub => hnot_sub fun A hA => hsub hA⟩

end AveragedQMANotSubsetPQP

end Papers.arxiv_2504_19470
