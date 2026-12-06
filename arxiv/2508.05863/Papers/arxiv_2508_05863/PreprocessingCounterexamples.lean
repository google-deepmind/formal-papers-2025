module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05863.Model
public import Papers.arxiv_2508_05863.Preprocessing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unguarded Proposition 4.1

Formalizes five counterexamples showing that each of the five structural hypotheses in
`BFEPInstance.prop_bound_dominated_terminals` (`Preprocessing.lean`)—in addition to
terminal-invariant marginal investment costs (`hInvestEq`, `main_revision_arxiv.tex:376`)—is
genuinely needed for the dual-reduction statement of Proposition 4.1
(`main_revision_arxiv.tex:387-392, 954-958`) of Legault, Cabral, and Sun (`arXiv:2508.05863v3`) to
hold:

1. `prop_bound_dominated_terminals_non_nat_rho_counterexample`: positive integer throughput
   sharing (`\rho \in \mathbb{N}_{>0}`, `hRho`), refuted when `\rho = 3/2`.
2. `prop_bound_dominated_terminals_initTermCharger_counterexample`: zero initial terminal fast
   chargers (`x_0.\widetilde{\chi} = 0`, `hInitZero`), refuted when
   `x_0.\widetilde{\chi} \neq 0`.
3. `prop_bound_dominated_terminals_negInvest_counterexample`: nonnegative marginal charger
   investment costs (`hInvestNonneg`), refuted when marginal terminal charger cost is negative.
4. `prop_bound_dominated_terminals_maintCost_counterexample`: terminal-invariant marginal fixed
   maintenance costs (`hMaintEq`), refuted when `H_p` depends on the terminal `j`.
5. `prop_bound_dominated_terminals_onRouteCost_counterexample`: route-constant on-route operating
   costs (`hOnRouteCost`), refuted when `c^{\widetilde{w}}_{ptrj}` depends on the terminal `j`.

## Main results

- `prop_bound_dominated_terminals_non_nat_rho_counterexample`
- `prop_bound_dominated_terminals_initTermCharger_counterexample`
- `prop_bound_dominated_terminals_negInvest_counterexample`
- `prop_bound_dominated_terminals_maintCost_counterexample`
- `prop_bound_dominated_terminals_onRouteCost_counterexample`

## Source correspondence

- `main_revision_arxiv.tex:387-392, 954-958`: Proposition 4.1, Eq. `(4)`, and its proof.
-/

public section

namespace Papers.arxiv_2508_05863

section Proposition1Counterexamples

private lemma prevState_eq_initial {R B I J K : Type*}
    [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) (x : StrategicPlan R B I J K inst.numPeriods)
    {p : Fin inst.numPeriods} (hp : p.1 = 0) :
    inst.prevState x p = inst.initialState := by
  simp [BFEPInstance.prevState_def, hp]

private lemma dom_cex_refutes_of_lt_sInf
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [LinearOrder J] (inst : BFEPInstance R B I J K)
    {x : StrategicPlan R B I J K inst.numPeriods}
    (hx : inst.IsStrategicFeasible x)
    (hlt : inst.bfepTotalCost x < sInf (inst.bfepTotalCost ''
      {x' | inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x'})) :
    sInf (inst.bfepTotalCost ''
        {x' | inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x'}) ≠
      inst.bfepOptimalValue ∧
    ∃ x₀, inst.IsStrategicFeasible x₀ ∧
      ¬ ∃ x', inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x' ∧
        inst.bfepTotalCost x' ≤ inst.bfepTotalCost x₀ := by
  have hopt : inst.bfepOptimalValue ≤ inst.bfepTotalCost x := by
    rw [BFEPInstance.bfepOptimalValue_def]
    exact sInf_le ⟨x, hx, rfl⟩
  refine ⟨ne_of_gt (hopt.trans_lt hlt), x, hx, fun ⟨x', hx', hb', hle⟩ ↦ ?_⟩
  have hsle : sInf (inst.bfepTotalCost ''
      {x' | inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x'}) ≤
      inst.bfepTotalCost x' := sInf_le ⟨x', ⟨hx', hb'⟩, rfl⟩
  exact not_lt_of_ge hsle (hle.trans_lt hlt)

private lemma bfepTotalCost_singlePeriod_le_of_feas
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) (hP : inst.numPeriods = 1)
    (p0 : Fin inst.numPeriods) (hp0 : p0.1 = 0) (hdisc : inst.discountFactor = 1)
    {x : StrategicPlan R B I J K inst.numPeriods}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p0 (x p0) y) :
    inst.bfepTotalCost x ≤
      ((inst.periodInvestCost x p0 + inst.maintCost p0 (x p0).toRealVec +
        inst.operationalCost p0 y.toReal : ℝ) : EReal) := by
  have huniq : (Finset.univ : Finset (Fin inst.numPeriods)) = {p0} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext; have := p.2; omega
  rw [BFEPInstance.bfepTotalCost_def, huniq, Finset.sum_singleton, hp0, zero_add, pow_one,
    hdisc, EReal.coe_one, one_mul, BFEPInstance.periodOperCost_def, EReal.coe_add,
    EReal.coe_add, add_assoc]
  exact add_le_add_right (add_le_add_right (inst.operationalValue_le_cost hy) _) _

private lemma bfepTotalCost_singlePeriod_ge
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) (hP : inst.numPeriods = 1)
    (p0 : Fin inst.numPeriods) (hp0 : p0.1 = 0) (hdisc : inst.discountFactor = 1)
    (x : StrategicPlan R B I J K inst.numPeriods) (c : ℝ)
    (hc : (c : EReal) ≤
      (inst.periodInvestCost x p0 : EReal) +
      ((inst.maintCost p0 (x p0).toRealVec : EReal) + inst.operationalValue p0 (x p0))) :
    (c : EReal) ≤ inst.bfepTotalCost x := by
  have huniq : (Finset.univ : Finset (Fin inst.numPeriods)) = {p0} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext; have := p.2; omega
  rw [BFEPInstance.bfepTotalCost_def, huniq, Finset.sum_singleton, hp0, zero_add, pow_one,
    hdisc, EReal.coe_one, one_mul, BFEPInstance.periodOperCost_def]
  exact hc

/-- Counterexample showing that Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`) fails
when the fast-charger sharing factor `\rho` is
non-integer (`\rho = 3/2`): splitting chargers across terminals reduces their combined integer
throughput (`2 * ⌊3/2⌋ = 2 < 3`). -/
theorem prop_bound_dominated_terminals_non_nat_rho_counterexample :
    ∃ (inst : BFEPInstance (Fin 2) Empty Empty (Fin 2) Empty),
      (∀ j, inst.initialState.termCharger j = 0) ∧
      (∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.investCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p j, 0 ≤ inst.investCost p (Pi.single (.inr (.inl j)) 1)) ∧
      (∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.maintCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
        inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t) ∧
      sInf (inst.bfepTotalCost ''
          {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) ≠
        inst.bfepOptimalValue ∧
      ∃ x, inst.IsStrategicFeasible x ∧
        ¬ ∃ x', inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x' ∧
          inst.bfepTotalCost x' ≤ inst.bfepTotalCost x := by
  let inst : BFEPInstance (Fin 2) Empty Empty (Fin 2) Empty :=
    { numPeriods := 1, numIntervals := 1, numIntervals_pos := Nat.one_pos
      batteryCap := Empty.elim, batteryCap_pos := fun b ↦ b.elim
      terminalsOf := fun r ↦ if r = 0 then Finset.univ else {1}
      fastSharing := (3 : ℝ) / 2, fastSharing_pos := by norm_num
      chargeTime := fun _ b ↦ Empty.elim b, chargeTime_pos := fun _ b ↦ b.elim
      demand := fun _ r _ ↦ if r = 0 then 3 else 0
      discountFactor := 1, discountFactor_pos := zero_lt_one, discountFactor_le_one := le_rfl
      initialState :=
        { depotCharger := fun i ↦ Empty.elim i, termCharger := fun _ ↦ 0
          depotBeb := fun _ b ↦ Empty.elim b, onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 0 }
      investBudget := fun _ ↦ 0, bebTarget := fun _ ↦ 0, retireCap := fun _ ↦ 0
      depotCap := Empty.elim, terminalCap := fun j ↦ if j = 0 then 2 else 1
      investCost := fun _ ↦ 0, maintCost := fun _ ↦ 0, maintCost_mono := fun _ _ _ _ ↦ le_rfl
      serviceCost := fun _ _ b ↦ Empty.elim b, serviceCost_nonneg := fun _ _ b ↦ b.elim
      idleCost := fun _ _ b ↦ Empty.elim b, idleCost_nonneg := fun _ _ b ↦ b.elim
      chargeCost := fun _ _ b ↦ Empty.elim b, chargeCost_nonneg := fun _ _ b ↦ b.elim
      onRouteCost := fun _ _ _ _ ↦ 0, onRouteCost_nonneg := fun _ _ _ _ ↦ le_rfl
      convCost := fun _ _ _ ↦ 0, convCost_nonneg := fun _ _ _ ↦ le_rfl }
  have hdom : (0 : Fin 2) ∈ inst.dominatedTerminals 1 := by
    rw [BFEPInstance.mem_dominatedTerminals_iff, BFEPInstance.isDominatedTerminal_iff]
    refine Or.inl ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
    · rw [BFEPInstance.mem_routesOf_iff] at hr ⊢
      have hr0 : r = 0 := by by_contra hne; simp [inst, hne] at hr
      subst hr0; simp [inst]
    · have h1 : (1 : Fin 2) ∈ inst.routesOf 0 :=
        hsub (by simp [BFEPInstance.mem_routesOf_iff, inst])
      simp [BFEPInstance.mem_routesOf_iff, inst] at h1
  have hbound : inst.dominatedChargerBound 1 ≤ 1 := by
    have hpeak : inst.peakTerminalRouteDemand 1 ≤ 3 := by
      rw [BFEPInstance.peakTerminalRouteDemand_def]
      refine Finset.sup_le fun pt _ ↦
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq ?_
      rw [Fin.sum_univ_two]; simp [inst]
    have hceil : Nat.ceil ((inst.peakTerminalRouteDemand 1 : ℝ) / inst.fastSharing) ≤ 2 := by
      refine Nat.ceil_le.mpr ?_
      have hp : (inst.peakTerminalRouteDemand 1 : ℝ) ≤ 3 := Nat.cast_le.mpr hpeak
      have hf : inst.fastSharing = (3 : ℝ) / 2 := rfl
      rw [hf]; linarith
    rw [BFEPInstance.dominatedChargerBound_def]
    have hc1 : inst.terminalCap 1 = 1 := rfl
    omega
  have hsInf : sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) = ⊤ := by
    refine eq_top_iff.mpr (le_sInf ?_)
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    have hxb' := inst.imposesDominatedTerminalBounds_iff.mp hxb
    have htc0 : (x 0).termCharger 0 ≤ 1 := (hxb' 1 0 hdom 0).trans hbound
    have htc1 : (x 0).termCharger 1 ≤ 1 := hx.termCharger_le 0 1
    have hconv0 : (x 0).convBus 0 = 0 := by
      have hret := hx.convBus_sum_le_retireCap 0
      rw [Fin.sum_univ_two] at hret
      have : inst.retireCap 0 = 0 := rfl
      omega
    have hno : ¬ ∃ y, inst.IsOperationalFeasible 0 (x 0) y := by
      rintro ⟨y, hy⟩
      have hc := (BFEPInstance.isOperationalConstraints_def inst 0 (x 0) y.toReal) ▸
        (inst.isOperationalFeasible_iff.mp hy)
      have hwn : ∀ j : Fin 2, (x 0).termCharger j ≤ 1 → y.wTilde 0 j 0 ≤ 1 := fun j hj ↦ by
        have hcj := hc.2.1 j 0
        have hm : 0 ∈ inst.routesOf j := by
          fin_cases j <;> simp [BFEPInstance.mem_routesOf_iff, inst]
        have hs : (y.wTilde 0 j 0 : ℝ) ≤ ∑ r ∈ inst.routesOf j, y.toReal.wTilde r j 0 := by
          rw [← OperationalVars.toReal_wTilde]
          exact Finset.single_le_sum (f := fun r ↦ y.toReal.wTilde r j 0)
            (fun r _ ↦ by rw [OperationalVars.toReal_wTilde]; exact Nat.cast_nonneg _) hm
        have hf : (y.wTilde 0 j 0 : ℝ) ≤ (3 : ℝ) / 2 := by
          have hxR : ((x 0).termCharger j : ℝ) ≤ 1 := by exact_mod_cast hj
          have hcf : inst.fastSharing = (3 : ℝ) / 2 := rfl
          rw [hcf] at hcj
          linarith
        by_contra hgt; push Not at hgt
        have h2 : (2 : ℝ) ≤ (y.wTilde 0 j 0 : ℝ) := Nat.cast_le.mpr hgt
        linarith
      have hw0n := hwn 0 htc0
      have hw1n := hwn 1 htc1
      have hwh0 : y.toReal.wHat 0 0 = 0 := by
        have hw := hc.2.2.2.2.2.2.2.2.1 0 0
        rw [hconv0, Nat.cast_zero] at hw
        rw [OperationalVars.toReal_wHat] at hw ⊢
        exact le_antisymm hw (Nat.cast_nonneg _)
      have hd := hc.2.2.1 0 0
      have hd3 : (inst.demand 0 0 0 : ℝ) = 3 := by
        change ((if (0 : Fin 2) = 0 then 3 else 0 : ℕ) : ℝ) = 3; simp
      have ht0 : inst.terminalsOf 0 = Finset.univ := rfl
      rw [Fintype.sum_empty, zero_add, hd3, ht0, Fin.sum_univ_two,
        OperationalVars.toReal_wTilde, OperationalVars.toReal_wTilde, hwh0, add_zero] at hd
      have h0R : (y.wTilde 0 0 0 : ℝ) ≤ 1 := by exact_mod_cast hw0n
      have h1R : (y.wTilde 0 1 0 : ℝ) ≤ 1 := by exact_mod_cast hw1n
      linarith
    have htop : inst.operationalValue 0 (x 0) = ⊤ := by
      rw [BFEPInstance.operationalValue_def]
      have hem : {y | inst.IsOperationalFeasible 0 (x 0) y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hno ⟨y, hy⟩
      rw [hem, Set.image_empty, sInf_empty]
    have huniq : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext p; simp [Subsingleton.elim p 0]
    rw [BFEPInstance.bfepTotalCost_def, huniq, Finset.sum_singleton, Fin.val_zero, zero_add,
      pow_one, show inst.discountFactor = 1 from rfl, EReal.coe_one, one_mul,
      BFEPInstance.periodOperCost_def, htop, EReal.coe_add_top, EReal.coe_add_top]
  let xpStar : StrategicState (Fin 2) Empty Empty (Fin 2) Empty :=
    { depotCharger := fun i ↦ Empty.elim i, termCharger := fun j ↦ if j = 0 then 2 else 0
      depotBeb := fun _ b ↦ Empty.elim b, onRouteBeb := fun r ↦ if r = 0 then 3 else 0
      convBus := fun _ ↦ 0 }
  let xStar : StrategicPlan (Fin 2) Empty Empty (Fin 2) Empty inst.numPeriods := fun _ ↦ xpStar
  let yStar : OperationalVars (Fin 2) Empty Empty (Fin 2) Empty
      inst.batteryCap inst.numIntervals ℕ :=
    { w := fun _ b ↦ Empty.elim b, v := fun _ b ↦ Empty.elim b, z := fun _ b ↦ Empty.elim b
      wTilde := fun r j _ ↦ if r = 0 ∧ j = 0 then 3 else 0, wHat := fun _ _ ↦ 0 }
  have hxStar : inst.IsStrategicFeasible xStar := by
    rw [BFEPInstance.isStrategicFeasible_iff]
    intro p; have : p = 0 := Subsingleton.elim p 0; subst this
    rw [prevState_eq_initial inst xStar rfl]
    refine ⟨by simp [BFEPInstance.periodInvestCost_apply, inst], fun i ↦ i.elim,
      fun j ↦ by fin_cases j <;> simp [inst, xStar, xpStar],
      fun b ↦ b.elim, by simp [inst, xStar, xpStar],
      by simp [inst, xStar, xpStar], Nat.zero_le _,
      by simp [inst, xStar, xpStar], fun i ↦ i.elim,
      fun j ↦ by fin_cases j <;> simp [inst, xStar, xpStar]⟩
  have hyStar : inst.IsOperationalFeasible 0 (xStar 0) yStar := by
    rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
    refine ⟨fun i ↦ i.elim, fun j t ↦ ?_, fun r t ↦ ?_, fun _ b ↦ b.elim, fun _ b ↦ b.elim,
      fun _ b ↦ b.elim, fun _ b ↦ b.elim, fun r t ↦ ?_, fun r t ↦ ?_, fun r j hj t ↦ ?_⟩
    · rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
      · have hsum : ∑ r ∈ inst.routesOf 0, yStar.toReal.wTilde r 0 t ≤ 3 := by
          calc ∑ r ∈ inst.routesOf 0, yStar.toReal.wTilde r 0 t
              ≤ ∑ r : Fin 2, yStar.toReal.wTilde r 0 t :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
                  rw [OperationalVars.toReal_wTilde]; exact Nat.cast_nonneg _
            _ = 3 := by rw [Fin.sum_univ_two]; simp [yStar]
        have hrhs : inst.fastSharing * ((xStar 0).termCharger 0 : ℝ) = 3 := by
          have hf : inst.fastSharing = (3 : ℝ) / 2 := rfl
          have ht : (xStar 0).termCharger 0 = 2 := rfl
          rw [hf, ht]; norm_num
        linarith
      · simp only [inst, BFEPInstance.routesOf_def]
        have hwt0 : yStar.toReal.wTilde 0 1 t = 0 := by simp [yStar]
        have hwt1 : yStar.toReal.wTilde 1 1 t = 0 := by simp [yStar]
        have hsum : ∑ r ∈ Finset.univ.filter (fun r : Fin 2 ↦ (1 : Fin 2) ∈
              if r = 0 then Finset.univ else {1}), yStar.toReal.wTilde r 1 t = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rcases (by fin_cases r <;> [left; right] <;> rfl : r = 0 ∨ r = 1) with rfl | rfl
          · exact hwt0
          · exact hwt1
        rw [hsum]
        exact mul_nonneg inst.fastSharing_pos.le (Nat.cast_nonneg _)
    · rcases (by fin_cases r <;> [left; right] <;> rfl : r = 0 ∨ r = 1) with rfl | rfl
      · have hd3 : (inst.demand 0 0 t : ℝ) = 3 := by simp [inst]
        have hterm : inst.terminalsOf 0 = Finset.univ := rfl
        rw [hd3, hterm, Fin.sum_univ_two]; simp [yStar]
      · have hd0 : (inst.demand 0 1 t : ℝ) = 0 := by simp [inst]
        rw [hd0]; simp [yStar]
    · rcases (by fin_cases r <;> [left; right] <;> rfl : r = 0 ∨ r = 1) with rfl | rfl
      · have hterm : inst.terminalsOf 0 = Finset.univ := rfl
        rw [hterm, Fin.sum_univ_two]; simp [xStar, xpStar, yStar]
      · have hterm : inst.terminalsOf 1 = {1} := rfl
        rw [hterm, Finset.sum_singleton]; simp [xStar, xpStar, yStar]
    · simp [xStar, xpStar, yStar]
    · rcases (by fin_cases r <;> [left; right] <;> rfl : r = 0 ∨ r = 1) with rfl | rfl <;>
        rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
      · exfalso; exact hj (Finset.mem_univ _)
      · exfalso; exact hj (Finset.mem_univ _)
      · simp [yStar]
      · exfalso; apply hj; simp [inst]
  have hcost : inst.bfepTotalCost xStar ≤ (0 : EReal) := by
    have h1 := bfepTotalCost_singlePeriod_le_of_feas inst rfl 0 rfl rfl hyStar
    have h0 : inst.periodInvestCost xStar 0 + inst.maintCost 0 (xStar 0).toRealVec +
        inst.operationalCost 0 yStar.toReal = 0 := by
      rw [BFEPInstance.periodInvestCost_apply, BFEPInstance.operationalCost_apply]
      simp [inst]
    rw [h0] at h1
    exact h1
  exact ⟨inst, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ ↦ rfl, dom_cex_refutes_of_lt_sInf inst hxStar
      (hcost.trans_lt (hsInf ▸ EReal.coe_lt_top 0))⟩

private abbrev mkDomFin2Inst (cap : Fin 2 → ℕ) (dem : ℕ) (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j) :
    BFEPInstance Unit Empty Empty (Fin 2) Empty where
  numPeriods := 1
  numIntervals := 1
  numIntervals_pos := Nat.one_pos
  batteryCap := Empty.elim
  batteryCap_pos := fun b ↦ b.elim
  terminalsOf := fun _ ↦ Finset.univ
  fastSharing := 1
  fastSharing_pos := zero_lt_one
  chargeTime := fun _ b ↦ Empty.elim b
  chargeTime_pos := fun _ b ↦ b.elim
  demand := fun _ _ _ ↦ dem
  discountFactor := 1
  discountFactor_pos := zero_lt_one
  discountFactor_le_one := le_rfl
  initialState :=
    { depotCharger := fun i ↦ Empty.elim i, termCharger := initTC
      depotBeb := fun _ b ↦ Empty.elim b, onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 0 }
  investBudget := fun _ ↦ 0
  bebTarget := fun _ ↦ 0
  retireCap := fun _ ↦ 0
  depotCap := Empty.elim
  terminalCap := cap
  investCost := fun _ ↦ invCost
  maintCost := fun _ ↦ maintCostFn
  maintCost_mono := fun _ ↦ hmaintMono
  serviceCost := fun _ _ b ↦ Empty.elim b
  serviceCost_nonneg := fun _ _ b ↦ b.elim
  idleCost := fun _ _ b ↦ Empty.elim b
  idleCost_nonneg := fun _ _ b ↦ b.elim
  chargeCost := fun _ _ b ↦ Empty.elim b
  chargeCost_nonneg := fun _ _ b ↦ b.elim
  onRouteCost := fun _ _ j _ ↦ orCost j
  onRouteCost_nonneg := fun _ _ j _ ↦ horNonneg j
  convCost := fun _ _ _ ↦ 0
  convCost_nonneg := fun _ _ _ ↦ le_rfl

private lemma mkDomFin2Inst_dom (cap : Fin 2 → ℕ) (hcap : cap 0 ≤ cap 1) (dem : ℕ)
    (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j) :
    (0 : Fin 2) ∈
      (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
        horNonneg).dominatedTerminals 1 := by
  rw [BFEPInstance.mem_dominatedTerminals_iff, BFEPInstance.isDominatedTerminal_iff]
  refine Or.inr ⟨by ext r; simp [BFEPInstance.mem_routesOf_iff, mkDomFin2Inst], ?_⟩
  rcases Nat.eq_or_lt_of_le hcap with heq | hlt
  · exact Or.inr ⟨heq, by decide⟩
  · exact Or.inl hlt

private lemma mkDomFin2Inst_bound (cap : Fin 2 → ℕ) (dem : ℕ) (hdem : dem ≤ cap 1)
    (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j) :
    (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
      horNonneg).dominatedChargerBound 1 = 0 := by
  let inst := mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
  have hpeak : inst.peakTerminalRouteDemand 1 ≤ dem := by
    rw [BFEPInstance.peakTerminalRouteDemand_def]
    exact Finset.sup_le fun pt _ ↦ by simp [inst, mkDomFin2Inst, BFEPInstance.routesOf_def]
  have hceil : Nat.ceil ((inst.peakTerminalRouteDemand 1 : ℝ) / inst.fastSharing) ≤ dem := by
    refine Nat.ceil_le.mpr ?_
    change ((inst.peakTerminalRouteDemand 1 : ℝ) / 1) ≤ (dem : ℝ)
    rw [div_one]; exact Nat.cast_le.mpr hpeak
  rw [BFEPInstance.dominatedChargerBound_def]
  change Nat.ceil ((inst.peakTerminalRouteDemand 1 : ℝ) / inst.fastSharing) - cap 1 = 0
  omega

private abbrev mkDomStar (tcStar : Fin 2 → ℕ) (orbStar : ℕ) :
    StrategicPlan Unit Empty Empty (Fin 2) Empty 1 :=
  fun _ ↦
    { depotCharger := fun i ↦ i.elim, termCharger := tcStar
      depotBeb := fun _ b ↦ b.elim, onRouteBeb := fun _ ↦ orbStar, convBus := fun _ ↦ 0 }

private lemma mkDomFin2Inst_feas_cost_le {cap : Fin 2 → ℕ} {dem : ℕ} {initTC tcStar : Fin 2 → ℕ}
    {orbStar : ℕ}
    {invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ}
    {hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v}
    {orCost : Fin 2 → ℝ} {horNonneg : ∀ j, 0 ≤ orCost j}
    (hTC_ge : ∀ j, initTC j ≤ tcStar j) (hTC_le : ∀ j, tcStar j ≤ cap j)
    (hdem_tc : dem ≤ tcStar 0) (hdem_orb : dem ≤ orbStar)
    (hInv_le : invCost
      ((mkDomStar tcStar orbStar 0).toRealVec -
        (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
          horNonneg).initialState.toRealVec) ≤ 0) :
    let inst := mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
    let xStar := mkDomStar tcStar orbStar
    inst.IsStrategicFeasible xStar ∧
      inst.bfepTotalCost xStar ≤
        ((invCost ((xStar 0).toRealVec - inst.initialState.toRealVec) +
          maintCostFn (xStar 0).toRealVec + orCost 0 * (dem : ℝ) : ℝ) : EReal) := by
  intro inst xStar
  let yStar : OperationalVars Unit Empty Empty (Fin 2) Empty
      inst.batteryCap inst.numIntervals ℕ :=
    { w := fun _ b ↦ b.elim, v := fun _ b ↦ b.elim, z := fun _ b ↦ b.elim
      wTilde := fun _ j _ ↦ if j = 0 then dem else 0, wHat := fun _ _ ↦ 0 }
  have hxStar : inst.IsStrategicFeasible xStar := by
    rw [BFEPInstance.isStrategicFeasible_iff]
    intro p; have : p = 0 := Subsingleton.elim p 0; subst this
    rw [BFEPInstance.periodInvestCost_apply, prevState_eq_initial inst xStar rfl]
    refine ⟨hInv_le, fun i ↦ i.elim, fun j ↦ hTC_ge j, fun b ↦ b.elim,
      Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, fun i ↦ i.elim, fun j ↦ hTC_le j⟩
  have hyStar : inst.IsOperationalFeasible 0 (xStar 0) yStar := by
    rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
    refine ⟨fun i ↦ i.elim, fun j t ↦ ?_, fun r t ↦ ?_, fun _ b ↦ b.elim, fun _ b ↦ b.elim,
      fun _ b ↦ b.elim, fun _ b ↦ b.elim, fun r t ↦ ?_, fun r t ↦ ?_, fun r j hj t ↦ ?_⟩
    · rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
      · have hr : inst.routesOf 0 = Finset.univ := by
          ext r; simp [BFEPInstance.mem_routesOf_iff, inst]
        rw [hr, Fintype.sum_subsingleton _ (), OperationalVars.toReal_wTilde]
        have hf : inst.fastSharing = 1 := rfl
        have ht : (xStar 0).termCharger 0 = tcStar 0 := rfl
        rw [hf, ht, one_mul]
        simp only [yStar, ↓reduceIte]
        exact Nat.cast_le.mpr hdem_tc
      · have hr : inst.routesOf 1 = Finset.univ := by
          ext r; simp [BFEPInstance.mem_routesOf_iff, inst]
        rw [hr, Fintype.sum_subsingleton _ (), OperationalVars.toReal_wTilde]
        have hy0 : yStar.wTilde () 1 t = 0 := by simp [yStar]
        rw [hy0, Nat.cast_zero]
        exact mul_nonneg inst.fastSharing_pos.le (Nat.cast_nonneg _)
    · have ht : inst.terminalsOf r = Finset.univ := rfl
      have hd : (inst.demand 0 r t : ℝ) = dem := rfl
      rw [ht, hd, Fin.sum_univ_two]; simp [yStar]
    · have ht : inst.terminalsOf r = Finset.univ := rfl
      rw [ht, Fin.sum_univ_two]
      simp only [yStar, OperationalVars.map_wTilde, Fin.isValue, one_ne_zero, ↓reduceIte,
        Nat.cast_zero, add_zero]
      exact Nat.cast_le.mpr hdem_orb
    · simp [yStar]
    · simp [inst] at hj
  have hle := bfepTotalCost_singlePeriod_le_of_feas inst rfl 0 rfl rfl hyStar
  have hop : inst.operationalCost 0 yStar.toReal = orCost 0 * (dem : ℝ) := by
    rw [BFEPInstance.operationalCost_apply, Fintype.sum_subsingleton _ ()]
    simp only [inst]
    rw [Fin.sum_univ_two]
    simp_rw [Fintype.sum_subsingleton _ (0 : ZMod 1)]
    simp [yStar]
  refine ⟨hxStar, ?_⟩
  rw [BFEPInstance.periodInvestCost_apply, BFEPInstance.prevState_def, hop] at hle
  simp only [Fin.val_zero, ↓reduceDIte] at hle
  exact hle

private lemma mkDomFin2Inst_dominated_sInf_ge
    (cap : Fin 2 → ℕ) (hcap : cap 0 ≤ cap 1) (dem : ℕ) (hdem : dem ≤ cap 1)
    (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j)
    (c : ℝ)
    (hstep : ∀ x,
      let inst := mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
      inst.IsStrategicFeasible x → (x 0).termCharger 0 = 0 →
      (c : EReal) ≤ inst.bfepTotalCost x) :
    let inst := mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
    (c : EReal) ≤ sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) := by
  intro inst
  have hdom := mkDomFin2Inst_dom cap hcap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
  have hbound :=
    mkDomFin2Inst_bound cap dem hdem initTC invCost maintCostFn hmaintMono orCost horNonneg
  refine le_sInf ?_
  rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
  have hxb' := inst.imposesDominatedTerminalBounds_iff.mp hxb
  have htc0 : (x 0).termCharger 0 = 0 :=
    Nat.eq_zero_of_le_zero ((hxb' 1 0 hdom 0).trans_eq hbound)
  exact hstep x hx htc0

private lemma mkDomFin2Inst_convBus_eq_zero
    (cap : Fin 2 → ℕ) (dem : ℕ) (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j)
    {x : StrategicPlan Unit Empty Empty (Fin 2) Empty 1}
    (hx : (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
      horNonneg).IsStrategicFeasible x) :
    (x 0).convBus () = 0 := by
  have hret := hx.convBus_sum_le_retireCap 0
  simp only [Finset.univ_unique, Finset.sum_singleton] at hret
  exact Nat.eq_zero_of_le_zero hret

private lemma mkDomFin2Inst_wTilde_eq_zero
    (cap : Fin 2 → ℕ) (dem : ℕ) (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j)
    {xp : StrategicState Unit Empty Empty (Fin 2) Empty}
    {y : OperationalVars Unit Empty Empty (Fin 2) Empty
      (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg).batteryCap
      (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
        horNonneg).numIntervals ℕ}
    (hy : (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
      horNonneg).IsOperationalFeasible 0 xp y)
    {j : Fin 2} (hj : xp.termCharger j = 0) :
    y.toReal.wTilde () j 0 = 0 := by
  let inst := mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
  have hc := (BFEPInstance.isOperationalConstraints_def inst 0 xp y.toReal) ▸
    (inst.isOperationalFeasible_iff.mp hy)
  have h := hc.2.1 j 0
  simp only [inst, mkDomFin2Inst, BFEPInstance.routesOf_def, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.mem_univ, Finset.filter_true, Finset.sum_singleton,
    hj, Nat.cast_zero, mul_zero, OperationalVars.toReal_wTilde] at h ⊢
  exact le_antisymm h (Nat.cast_nonneg _)

private lemma mkDomFin2Inst_wHat_eq_zero
    (cap : Fin 2 → ℕ) (dem : ℕ) (initTC : Fin 2 → ℕ)
    (invCost maintCostFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ)
    (hmaintMono : ∀ u v, u ≤ v → maintCostFn u ≤ maintCostFn v)
    (orCost : Fin 2 → ℝ) (horNonneg : ∀ j, 0 ≤ orCost j)
    {xp : StrategicState Unit Empty Empty (Fin 2) Empty}
    {y : OperationalVars Unit Empty Empty (Fin 2) Empty
      (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg).batteryCap
      (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
        horNonneg).numIntervals ℕ}
    (hy : (mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost
      horNonneg).IsOperationalFeasible 0 xp y)
    (hconv : xp.convBus () = 0) :
    y.toReal.wHat () 0 = 0 := by
  let inst := mkDomFin2Inst cap dem initTC invCost maintCostFn hmaintMono orCost horNonneg
  have hc := (BFEPInstance.isOperationalConstraints_def inst 0 xp y.toReal) ▸
    (inst.isOperationalFeasible_iff.mp hy)
  have h := hc.2.2.2.2.2.2.2.2.1 () 0
  rw [hconv, Nat.cast_zero] at h
  rw [OperationalVars.toReal_wHat] at h ⊢
  exact le_antisymm h (Nat.cast_nonneg _)

/-- Counterexample showing that Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`) fails
when the initial state has nonzero chargers
installed at a dominated terminal (`initialState.termCharger ≠ 0`). -/
theorem prop_bound_dominated_terminals_initTermCharger_counterexample :
    ∃ (inst : BFEPInstance Unit Empty Empty (Fin 2) Empty),
      (∃ ρNat : ℕ, 0 < ρNat ∧ inst.fastSharing = (ρNat : ℝ)) ∧
      (∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.investCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p j, 0 ≤ inst.investCost p (Pi.single (.inr (.inl j)) 1)) ∧
      (∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.maintCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
        inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t) ∧
      sInf (inst.bfepTotalCost ''
          {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) ≠
        inst.bfepOptimalValue ∧
      ∃ x, inst.IsStrategicFeasible x ∧
        ¬ ∃ x', inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x' ∧
          inst.bfepTotalCost x' ≤ inst.bfepTotalCost x := by
  let cap : Fin 2 → ℕ := fun _ ↦ 2
  let initTC : Fin 2 → ℕ := fun j ↦ if j = 0 then 2 else 0
  let inst := mkDomFin2Inst cap 0 initTC 0 0 (fun _ _ _ ↦ le_rfl) (fun _ ↦ 0) (fun _ ↦ le_rfl)
  have hdom := mkDomFin2Inst_dom cap le_rfl 0 initTC 0 0 (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ 0) (fun _ ↦ le_rfl)
  have hbound := mkDomFin2Inst_bound cap 0 (Nat.zero_le _) initTC 0 0 (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ 0) (fun _ ↦ le_rfl)
  have hsInf : sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) = ⊤ := by
    have hem : {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxb⟩ ↦ ?_
      have hxb' := inst.imposesDominatedTerminalBounds_iff.mp hxb
      have h1 : (x 0).termCharger 0 ≤ 0 := (hxb' 1 0 hdom 0).trans_eq hbound
      have h2 : 2 ≤ (x 0).termCharger 0 := by
        have hm := ((inst.isStrategicFeasible_iff.mp hx) 0).2.2.1 0
        rw [prevState_eq_initial inst x rfl] at hm
        exact hm
      omega
    rw [hem, Set.image_empty, sInf_empty]
  obtain ⟨hxStar, hcost⟩ := mkDomFin2Inst_feas_cost_le (cap := cap) (dem := 0) (initTC := initTC)
    (tcStar := initTC) (orbStar := 0) (invCost := 0) (maintCostFn := 0)
    (hmaintMono := fun _ _ _ ↦ le_rfl) (orCost := fun _ ↦ 0) (horNonneg := fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> decide) (Nat.zero_le _) le_rfl (by simp)
  have hcost0 : inst.bfepTotalCost (mkDomStar initTC 0) ≤ (0 : EReal) := by
    simpa using hcost
  exact ⟨inst, ⟨1, Nat.one_pos, by simp [inst]⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ ↦ rfl, dom_cex_refutes_of_lt_sInf inst hxStar
      (hcost0.trans_lt (hsInf ▸ EReal.coe_lt_top 0))⟩

/-- Counterexample showing that Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`) fails
when the marginal investment cost of a terminal
fast charger is negative. -/
theorem prop_bound_dominated_terminals_negInvest_counterexample :
    ∃ (inst : BFEPInstance Unit Empty Empty (Fin 2) Empty),
      (∃ ρNat : ℕ, 0 < ρNat ∧ inst.fastSharing = (ρNat : ℝ)) ∧
      (∀ j, inst.initialState.termCharger j = 0) ∧
      (∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.investCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.maintCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
        inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t) ∧
      sInf (inst.bfepTotalCost ''
          {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) ≠
        inst.bfepOptimalValue ∧
      ∃ x, inst.IsStrategicFeasible x ∧
        ¬ ∃ x', inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x' ∧
          inst.bfepTotalCost x' ≤ inst.bfepTotalCost x := by
  let invCost : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ -(v (.inr (.inl 0)) + v (.inr (.inl 1)))
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c v ↦ by simp; ring }
  let cap : Fin 2 → ℕ := fun _ ↦ 1
  let inst := mkDomFin2Inst cap 0 (fun _ ↦ 0) invCost 0 (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ 0) (fun _ ↦ le_rfl)
  have hsInf : ((-1 : ℝ) : EReal) ≤ sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) :=
    mkDomFin2Inst_dominated_sInf_ge cap le_rfl 0 (Nat.zero_le _) (fun _ ↦ 0) invCost 0
      (fun _ _ _ ↦ le_rfl) (fun _ ↦ 0) (fun _ ↦ le_rfl) (-1) fun x hx htc0 ↦ by
      have htc1 : (x 0).termCharger 1 ≤ 1 := hx.termCharger_le 0 1
      have hinv : (-1 : ℝ) ≤ inst.periodInvestCost x 0 := by
        rw [BFEPInstance.periodInvestCost_apply, prevState_eq_initial inst x rfl]
        simp only [inst, invCost, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
          StrategicState.toRealVec_termCharger, Nat.cast_zero, sub_zero, htc0]
        have h1 : ((x 0).termCharger 1 : ℝ) ≤ 1 := by exact_mod_cast htc1
        linarith
      have hmaint : inst.maintCost 0 (x 0).toRealVec = 0 := by simp [inst]
      refine bfepTotalCost_singlePeriod_ge inst rfl 0 rfl rfl x (-1) ?_
      rw [hmaint, EReal.coe_zero, zero_add]
      calc ((-1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) + 0 := (add_zero _).symm
        _ ≤ (inst.periodInvestCost x 0 : EReal) + inst.operationalValue 0 (x 0) :=
            add_le_add (EReal.coe_le_coe_iff.mpr hinv) (inst.operationalValue_nonneg 0 (x 0))
  obtain ⟨hxStar, hcost⟩ := mkDomFin2Inst_feas_cost_le (cap := cap) (dem := 0) (initTC := fun _ ↦ 0)
    (tcStar := fun _ ↦ 1) (orbStar := 0) (invCost := invCost) (maintCostFn := 0)
    (hmaintMono := fun _ _ _ ↦ le_rfl) (orCost := fun _ ↦ 0) (horNonneg := fun _ ↦ le_rfl)
    (fun _ ↦ Nat.zero_le _) (fun _ ↦ le_rfl) (Nat.zero_le _) le_rfl (by simp [invCost])
  have hcost2 : inst.bfepTotalCost (mkDomStar (fun _ ↦ 1) 0) ≤ ((-2 : ℝ) : EReal) :=
    hcost.trans_eq (congrArg (fun r : ℝ ↦ (r : EReal)) (by simp [invCost]; norm_num))
  have hlt : inst.bfepTotalCost (mkDomStar (fun _ ↦ 1) 0) < sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) :=
    lt_of_le_of_lt hcost2 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hsInf)
  exact ⟨inst, ⟨1, Nat.one_pos, by simp [inst]⟩, fun _ ↦ rfl,
    fun _ j₁ j₂ ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp [inst, invCost],
    fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl, dom_cex_refutes_of_lt_sInf inst hxStar hlt⟩

/-- Counterexample showing that Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`) fails
when the fixed maintenance cost `H_p` depends on
which terminal hosts the charger. -/
theorem prop_bound_dominated_terminals_maintCost_counterexample :
    ∃ (inst : BFEPInstance Unit Empty Empty (Fin 2) Empty),
      (∃ ρNat : ℕ, 0 < ρNat ∧ inst.fastSharing = (ρNat : ℝ)) ∧
      (∀ j, inst.initialState.termCharger j = 0) ∧
      (∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.investCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p j, 0 ≤ inst.investCost p (Pi.single (.inr (.inl j)) 1)) ∧
      (∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
        inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t) ∧
      sInf (inst.bfepTotalCost ''
          {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) ≠
        inst.bfepOptimalValue ∧
      ∃ x, inst.IsStrategicFeasible x ∧
        ¬ ∃ x', inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x' ∧
          inst.bfepTotalCost x' ≤ inst.bfepTotalCost x := by
  let maintFn : (StrategicIdx Unit Empty Empty (Fin 2) Empty → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ 10 * v (.inr (.inl 1))
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c v ↦ by simp; ring }
  have hmaintMono : ∀ u v, u ≤ v → maintFn u ≤ maintFn v := fun u v h ↦ by
    change 10 * u (.inr (.inl 1)) ≤ 10 * v (.inr (.inl 1))
    linarith [h (.inr (.inl 1))]
  let cap : Fin 2 → ℕ := fun _ ↦ 1
  let inst := mkDomFin2Inst cap 1 (fun _ ↦ 0) 0 maintFn hmaintMono (fun _ ↦ 0) (fun _ ↦ le_rfl)
  have hsInf : ((10 : ℝ) : EReal) ≤ sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) :=
    mkDomFin2Inst_dominated_sInf_ge cap le_rfl 1 le_rfl (fun _ ↦ 0) 0 maintFn hmaintMono
      (fun _ ↦ 0) (fun _ ↦ le_rfl) 10 fun x hx htc0 ↦ by
      have hconv0 : (x 0).convBus () = 0 :=
        mkDomFin2Inst_convBus_eq_zero cap 1 (fun _ ↦ 0) 0 maintFn hmaintMono
          (fun _ ↦ 0) (fun _ ↦ le_rfl) hx
      by_cases htc1 : 1 ≤ (x 0).termCharger 1
      · have hm : (10 : ℝ) ≤ inst.maintCost 0 (x 0).toRealVec := by
          simp only [inst, maintFn, LinearMap.coe_mk, AddHom.coe_mk,
            StrategicState.toRealVec_termCharger]
          have h1 : (1 : ℝ) ≤ ((x 0).termCharger 1 : ℝ) := by exact_mod_cast htc1
          linarith
        have hinv : inst.periodInvestCost x 0 = 0 := by
          simp [BFEPInstance.periodInvestCost_apply, inst]
        refine bfepTotalCost_singlePeriod_ge inst rfl 0 rfl rfl x 10 ?_
        rw [hinv, EReal.coe_zero, zero_add]
        calc ((10 : ℝ) : EReal) = ((10 : ℝ) : EReal) + 0 := (add_zero _).symm
          _ ≤ (inst.maintCost 0 (x 0).toRealVec : EReal) + inst.operationalValue 0 (x 0) :=
              add_le_add (EReal.coe_le_coe_iff.mpr hm) (inst.operationalValue_nonneg 0 (x 0))
      · have htc1z : (x 0).termCharger 1 = 0 := by omega
        have hno : ¬ ∃ y, inst.IsOperationalFeasible 0 (x 0) y := by
          rintro ⟨y, hy⟩
          have hc := (BFEPInstance.isOperationalConstraints_def inst 0 (x 0) y.toReal) ▸
            (inst.isOperationalFeasible_iff.mp hy)
          have hwt0 := mkDomFin2Inst_wTilde_eq_zero cap 1 (fun _ ↦ 0) 0 maintFn hmaintMono
            (fun _ ↦ 0) (fun _ ↦ le_rfl) hy htc0
          have hwt1 := mkDomFin2Inst_wTilde_eq_zero cap 1 (fun _ ↦ 0) 0 maintFn hmaintMono
            (fun _ ↦ 0) (fun _ ↦ le_rfl) hy htc1z
          have hwh := mkDomFin2Inst_wHat_eq_zero cap 1 (fun _ ↦ 0) 0 maintFn hmaintMono
            (fun _ ↦ 0) (fun _ ↦ le_rfl) hy hconv0
          have hd := hc.2.2.1 () 0
          simp only [inst, mkDomFin2Inst, Nat.cast_one] at hd
          rw [Fin.sum_univ_two, hwt0, hwt1, hwh] at hd
          norm_num at hd
        have htop : inst.operationalValue 0 (x 0) = ⊤ := by
          rw [BFEPInstance.operationalValue_def]
          have hem : {y | inst.IsOperationalFeasible 0 (x 0) y} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hno ⟨y, hy⟩
          rw [hem, Set.image_empty, sInf_empty]
        exact bfepTotalCost_singlePeriod_ge inst rfl 0 rfl rfl x 10 (by
          rw [htop, EReal.coe_add_top, EReal.coe_add_top]; exact le_top)
  let tcStar : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
  obtain ⟨hxStar, hcost⟩ := mkDomFin2Inst_feas_cost_le (cap := cap) (dem := 1) (initTC := fun _ ↦ 0)
    (tcStar := tcStar) (orbStar := 1) (invCost := 0) (maintCostFn := maintFn)
    (hmaintMono := hmaintMono) (orCost := fun _ ↦ 0) (horNonneg := fun _ ↦ le_rfl)
    (fun _ ↦ Nat.zero_le _) (fun j ↦ by fin_cases j <;> decide) le_rfl le_rfl (by simp)
  have hcost0 : inst.bfepTotalCost (mkDomStar tcStar 1) ≤ (0 : EReal) := by
    refine hcost.trans_eq ?_; simp [maintFn, tcStar]
  have hlt : inst.bfepTotalCost (mkDomStar tcStar 1) < sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) :=
    lt_of_le_of_lt hcost0 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hsInf)
  exact ⟨inst, ⟨1, Nat.one_pos, by simp [inst]⟩, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl,
    fun _ _ _ _ _ _ _ ↦ rfl, dom_cex_refutes_of_lt_sInf inst hxStar hlt⟩

/-- Counterexample showing that Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`) fails
when the on-route operating cost
`c^{\widetilde{w}}_{ptrj}` depends on the terminal `j`. -/
theorem prop_bound_dominated_terminals_onRouteCost_counterexample :
    ∃ (inst : BFEPInstance Unit Empty Empty (Fin 2) Empty),
      (∃ ρNat : ℕ, 0 < ρNat ∧ inst.fastSharing = (ρNat : ℝ)) ∧
      (∀ j, inst.initialState.termCharger j = 0) ∧
      (∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.investCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      (∀ p j, 0 ≤ inst.investCost p (Pi.single (.inr (.inl j)) 1)) ∧
      (∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
        inst.maintCost p (Pi.single (.inr (.inl j₂)) 1)) ∧
      sInf (inst.bfepTotalCost ''
          {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) ≠
        inst.bfepOptimalValue ∧
      ∃ x, inst.IsStrategicFeasible x ∧
        ¬ ∃ x', inst.IsStrategicFeasible x' ∧ inst.ImposesDominatedTerminalBounds x' ∧
          inst.bfepTotalCost x' ≤ inst.bfepTotalCost x := by
  let orCost : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 10
  have horNonneg : ∀ j, 0 ≤ orCost j := fun j ↦ by fin_cases j <;> norm_num [orCost]
  let cap : Fin 2 → ℕ := fun _ ↦ 1
  let inst := mkDomFin2Inst cap 1 (fun _ ↦ 0) 0 0 (fun _ _ _ ↦ le_rfl) orCost horNonneg
  have hsInf : ((10 : ℝ) : EReal) ≤ sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) :=
    mkDomFin2Inst_dominated_sInf_ge cap le_rfl 1 le_rfl (fun _ ↦ 0) 0 0 (fun _ _ _ ↦ le_rfl)
      orCost horNonneg 10 fun x hx htc0 ↦ by
      have hconv0 : (x 0).convBus () = 0 :=
        mkDomFin2Inst_convBus_eq_zero cap 1 (fun _ ↦ 0) 0 0 (fun _ _ _ ↦ le_rfl)
          orCost horNonneg hx
      have hq : ((10 : ℝ) : EReal) ≤ inst.operationalValue 0 (x 0) := by
        rw [BFEPInstance.operationalValue_def]
        refine le_sInf ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have hc := (BFEPInstance.isOperationalConstraints_def inst 0 (x 0) y.toReal) ▸
          (inst.isOperationalFeasible_iff.mp hy)
        have hwt0 := mkDomFin2Inst_wTilde_eq_zero cap 1 (fun _ ↦ 0) 0 0 (fun _ _ _ ↦ le_rfl)
          orCost horNonneg hy htc0
        have hwh := mkDomFin2Inst_wHat_eq_zero cap 1 (fun _ ↦ 0) 0 0 (fun _ _ _ ↦ le_rfl)
          orCost horNonneg hy hconv0
        have hd := hc.2.2.1 () 0
        simp only [inst, mkDomFin2Inst, Nat.cast_one] at hd
        rw [Fin.sum_univ_two, hwt0, hwh, zero_add, add_zero] at hd
        have hcost_ge : 10 * y.toReal.wTilde () 1 0 ≤ inst.operationalCost 0 y.toReal := by
          rw [BFEPInstance.operationalCost_apply, Fintype.sum_subsingleton _ ()]
          have hw : (∑ b : Empty, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
              inst.serviceCost 0 () b s t * y.toReal.w () b s t) = 0 := Fintype.sum_empty _
          have hv : (∑ b : Empty, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
              inst.idleCost 0 () b s t * y.toReal.v () b s t) = 0 := Fintype.sum_empty _
          have hz : (∑ b : Empty, ∑ i : Empty, ∑ k : Empty, ∑ s : Fin (inst.batteryCap b),
              ∑ t : ZMod inst.numIntervals,
                inst.chargeCost 0 () b i k s t * y.toReal.z () b i k s t) = 0 := Fintype.sum_empty _
          have hwc : (∑ t : ZMod inst.numIntervals, inst.convCost 0 () t * y.toReal.wHat () t) =
              0 :=
            Finset.sum_eq_zero fun t _ ↦ by change 0 * y.toReal.wHat () t = 0; exact zero_mul _
          have ht : inst.terminalsOf () = Finset.univ := rfl
          simp only [hw, hv, hz, hwc, zero_add, add_zero, ht]
          rw [Fin.sum_univ_two, Fintype.sum_subsingleton _ (0 : ZMod 1),
            Fintype.sum_subsingleton _ (0 : ZMod 1)]
          change 10 * y.toReal.wTilde () 1 0 ≤
            orCost 0 * y.toReal.wTilde () 0 0 + orCost 1 * y.toReal.wTilde () 1 0
          have hoc0 : orCost 0 = 0 := rfl
          have hoc1 : orCost 1 = 10 := rfl
          rw [hoc0, hoc1, zero_mul, zero_add]
        have hwe : (∑ b : Empty, ∑ s : Fin (inst.batteryCap b), y.toReal.w () b s 0) = 0 :=
          Fintype.sum_empty _
        rw [hwe, zero_add] at hd
        linarith
      have hinv : inst.periodInvestCost x 0 = 0 := by
        simp [BFEPInstance.periodInvestCost_apply, inst]
      have hmaint : inst.maintCost 0 (x 0).toRealVec = 0 := by simp [inst]
      refine bfepTotalCost_singlePeriod_ge inst rfl 0 rfl rfl x 10 ?_
      simp only [hinv, hmaint, EReal.coe_zero, zero_add]
      exact hq
  let tcStar : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
  obtain ⟨hxStar, hcost⟩ := mkDomFin2Inst_feas_cost_le (cap := cap) (dem := 1) (initTC := fun _ ↦ 0)
    (tcStar := tcStar) (orbStar := 1) (invCost := 0) (maintCostFn := 0)
    (hmaintMono := fun _ _ _ ↦ le_rfl) (orCost := orCost) (horNonneg := horNonneg)
    (fun _ ↦ Nat.zero_le _) (fun j ↦ by fin_cases j <;> decide) le_rfl le_rfl (by simp)
  have hcost0 : inst.bfepTotalCost (mkDomStar tcStar 1) ≤ (0 : EReal) := by
    refine hcost.trans_eq ?_; simp [orCost]
  have hlt : inst.bfepTotalCost (mkDomStar tcStar 1) < sInf (inst.bfepTotalCost ''
      {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) :=
    lt_of_le_of_lt hcost0 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hsInf)
  exact ⟨inst, ⟨1, Nat.one_pos, by simp [inst]⟩, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl,
    fun _ _ _ ↦ rfl, dom_cex_refutes_of_lt_sInf inst hxStar hlt⟩

end Proposition1Counterexamples

end Papers.arxiv_2508_05863
