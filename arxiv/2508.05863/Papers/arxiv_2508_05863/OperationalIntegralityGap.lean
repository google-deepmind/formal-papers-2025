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
public import Papers.arxiv_2508_05863.Properties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operational LP vs. IP Fleet-Sizing Integrality Gap

Formalizes Proposition 7.1 from Appendix Sec. 1 of
Legault, Cabral, and Sun (`arXiv:2508.05863v3`) under standard Lean axioms.

## Main definitions

- `lpVsIpInst`: single-period, three-interval BFEP instance with depot BEB capacity `2`, uniform
  unit demand, and charging duration `2`.
- `lpVsIpState`: strategic state allocating three depot chargers and `n` depot BEBs.
- `lpVsIpLP`: fractional LP-feasible schedule for `n = 2` depot BEBs.
- `lpVsIpInt`: integer operational circulation for `n = 3` depot BEBs.

## Main results

- `lpVsIpState_strategicFeasible`: strategic feasibility of `lpVsIpState n` for every `n : ℕ`.
- `lpVsIpLP_feasible`: LP feasibility of `lpVsIpLP` at fleet size `n = 2`.
- `lpVsIp_lp_fleet_ge_two`: sharp LP fleet-size lower bound `2 ≤ n`.
- `lpVsIp_ip_infeasible_of_le_two`: integer operational infeasibility for every `n ≤ 2`.
- `lpVsIpInt_feasible`: integer operational feasibility of `lpVsIpInt` at fleet size `n = 3`.
- `prop_lp_vs_ip`: combined operational LP-vs-IP fleet-sizing integrality gap theorem.

## Source correspondence

- `main_revision_arxiv.tex:943-952` (Proposition 7.1):
  `prop_lp_vs_ip`, `lpVsIp_lp_fleet_ge_two`, `lpVsIp_ip_infeasible_of_le_two`,
  `lpVsIpInt_feasible`.
-/

public section

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

/-! ### Instance and Strategic States -/

/-- Single-period, three-interval BFEP instance with depot BEB battery capacity `2`, uniform
unit demand, and charging duration `2` for Proposition 7.1. -/
@[expose] def lpVsIpInst : BFEPInstance Unit Unit Unit Unit Unit where
  numPeriods := 1
  numIntervals := 3
  numIntervals_pos := by decide
  batteryCap := fun _ ↦ 2
  batteryCap_pos := fun _ ↦ by decide
  terminalsOf := fun _ ↦ ∅
  fastSharing := 1
  fastSharing_pos := by norm_num
  chargeTime := fun _ _ _ _ _ ↦ 2
  chargeTime_pos := fun _ _ _ _ _ ↦ by decide
  demand := fun _ _ _ ↦ 1
  discountFactor := 1
  discountFactor_pos := by norm_num
  discountFactor_le_one := le_rfl
  initialState :=
    { depotCharger := fun _ _ ↦ 0
      termCharger := fun _ ↦ 0
      depotBeb := fun _ _ ↦ 0
      onRouteBeb := fun _ ↦ 0
      convBus := fun _ ↦ 0 }
  investBudget := fun _ ↦ 0
  bebTarget := fun _ ↦ 0
  retireCap := fun _ ↦ 0
  depotCap := fun _ ↦ 3
  terminalCap := fun _ ↦ 0
  investCost := fun _ ↦ 0
  maintCost := fun _ ↦ 0
  maintCost_mono := fun _ _ _ _ ↦ le_rfl
  serviceCost := fun _ _ _ _ _ ↦ 0
  serviceCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
  idleCost := fun _ _ _ _ _ ↦ 0
  idleCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
  chargeCost := fun _ _ _ _ _ _ _ ↦ 0
  chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ le_rfl
  onRouteCost := fun _ _ _ _ ↦ 0
  onRouteCost_nonneg := fun _ _ _ _ ↦ le_rfl
  convCost := fun _ _ _ ↦ 0
  convCost_nonneg := fun _ _ _ ↦ le_rfl

/-- Scoped `NeZero lpVsIpInst.numPeriods` instance. -/
scoped instance instNeZeroLpVsIpPeriods : NeZero lpVsIpInst.numPeriods :=
  ⟨by dsimp [lpVsIpInst]; decide⟩

/-- Scoped `NeZero (lpVsIpInst.batteryCap ())` instance. -/
scoped instance instNeZeroLpVsIpCap : NeZero (lpVsIpInst.batteryCap ()) :=
  ⟨(lpVsIpInst.batteryCap_pos ()).ne'⟩

/-- Strategic state allocating three depot chargers and `n` depot BEBs, with all terminal,
on-route, and conventional-bus decisions set to zero. -/
@[expose] def lpVsIpState (n : ℕ) : StrategicState Unit Unit Unit Unit Unit where
  depotCharger := fun _ _ ↦ 3
  termCharger := fun _ ↦ 0
  depotBeb := fun _ _ ↦ n
  onRouteBeb := fun _ ↦ 0
  convBus := fun _ ↦ 0

/-- The constant strategic plan at `lpVsIpState n` satisfies all strategic constraints of
`lpVsIpInst` for every `n : ℕ`. -/
theorem lpVsIpState_strategicFeasible (n : ℕ) :
    lpVsIpInst.IsStrategicFeasible (fun _ ↦ lpVsIpState n) := by
  rw [BFEPInstance.isStrategicFeasible_iff]
  intro p
  fin_cases p
  simp [BFEPInstance.periodInvestCost_apply, BFEPInstance.prevState_def, lpVsIpInst, lpVsIpState]

/-! ### Helper Summation Lemmas -/

private lemma sum_cap_two {α : Type*} [AddCommMonoid α]
    (f : Fin (lpVsIpInst.batteryCap ()) → α) :
    ∑ s : Fin (lpVsIpInst.batteryCap ()), f s = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  calc
    ∑ s : Fin (lpVsIpInst.batteryCap ()), f s
      = ∑ s : Fin 2, f ⟨s.1, s.2⟩ := rfl
    _ = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
        rw [Fin.sum_univ_two]
        rfl

private lemma sum_cap_three {α : Type*} [AddCommMonoid α]
    (f : Fin (lpVsIpInst.batteryCap () + 1) → α) :
    ∑ s : Fin (lpVsIpInst.batteryCap () + 1), f s =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  calc
    ∑ s : Fin (lpVsIpInst.batteryCap () + 1), f s
      = ∑ s : Fin 3, f ⟨s.1, s.2⟩ := rfl
    _ = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
        rw [Fin.sum_univ_three]
        rfl

private lemma sum_zmod_three {α : Type*} [AddCommMonoid α]
    (f : ZMod lpVsIpInst.numIntervals → α) :
    ∑ t : ZMod lpVsIpInst.numIntervals, f t = f 0 + f 1 + f 2 := by
  calc
    ∑ t : ZMod lpVsIpInst.numIntervals, f t
      = ∑ t : Fin 3, f t := rfl
    _ = f 0 + f 1 + f 2 := Fin.sum_univ_three _

/-! ### LP Feasibility and Fleet-Size Lower Bound -/

/-- Fractional LP-feasible operational solution `w^t_1 = w^t_2 = z^t_0 = 1 / 2` for `n = 2`. -/
@[expose] noncomputable def lpVsIpLP :
    OperationalVars Unit Unit Unit Unit Unit lpVsIpInst.batteryCap
      lpVsIpInst.numIntervals ℝ where
  w := fun _ _ _ _ ↦ 1 / 2
  v := fun _ _ _ _ ↦ 0
  z := fun _ _ _ _ s _ ↦ if s.1 = 0 then 1 / 2 else 0
  wTilde := fun _ _ _ ↦ 0
  wHat := fun _ _ ↦ 0

/-- The fractional schedule `lpVsIpLP` is LP-feasible for `lpVsIpState 2`. -/
theorem lpVsIpLP_feasible :
    lpVsIpInst.IsOperationalLPFeasible 0 (lpVsIpState 2) lpVsIpLP := by
  rw [BFEPInstance.isOperationalLPFeasible_iff, BFEPInstance.operationalVars_nonneg_iff,
    BFEPInstance.isOperationalConstraints_def]
  have hcap : ∀ b, lpVsIpInst.batteryCap b = 2 := fun _ ↦ rfl
  have hct : ∀ r b i k s, lpVsIpInst.chargeTime r b i k s = 2 := fun _ _ _ _ _ ↦ rfl
  have hterm : ∀ r, lpVsIpInst.terminalsOf r = ∅ := fun _ ↦ rfl
  have hdem : ∀ r t, (lpVsIpInst.demand 0 r t : ℝ) = 1 := fun _ _ ↦ by
    dsimp [lpVsIpInst]; norm_num
  have hfast : lpVsIpInst.fastSharing = 1 := rfl
  have hro : ∀ j, lpVsIpInst.routesOf j = ∅ := fun _ ↦ by
    simp [BFEPInstance.routesOf_def, hterm]
  refine ⟨⟨fun _ _ _ _ ↦ by norm_num [lpVsIpLP],
    fun _ _ _ _ ↦ by norm_num [lpVsIpLP],
    fun _ _ _ _ s _ ↦ by dsimp [lpVsIpLP]; split_ifs <;> norm_num,
    fun _ _ _ ↦ by norm_num [lpVsIpLP],
    fun _ _ ↦ by norm_num [lpVsIpLP]⟩, ?_⟩
  refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_, fun r t ↦ ?_, fun r b t ↦ ?_,
    fun r b t s hs1 hs2 ↦ ?_, fun r b t ↦ ?_, fun r b ↦ ?_, fun r t ↦ ?_,
    fun r t ↦ ?_, fun r j _ t ↦ rfl⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, hct]
    rw [sum_cap_two]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [lpVsIpLP, lpVsIpState]
    norm_num
  · simp [hro, hfast, lpVsIpState]
  · simp only [Finset.univ_unique, Finset.sum_singleton, hdem, hterm, Finset.sum_empty, add_zero]
    rw [sum_cap_two]
    dsimp [lpVsIpLP]
    norm_num
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [sum_cap_two]
    dsimp [lpVsIpLP]
    norm_num
  · have hs_eq : s = 1 := by
      have hs2' : s < 2 := by simpa [hcap b] using hs2
      omega
    subst hs_eq
    dsimp [lpVsIpLP]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
  · dsimp [lpVsIpLP]
    simp only [Finset.univ_unique, Finset.sum_singleton]
  · simp only [Finset.univ_unique, Finset.sum_singleton, hct, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    rw [sum_cap_two, sum_cap_three, sum_cap_two]
    dsimp [lpVsIpLP, lpVsIpState]
    norm_num
  · simp [hterm, lpVsIpState]
  · simp [lpVsIpLP, lpVsIpState]

private lemma lpVsIp_lp_charge_bounds {n : ℕ}
    {y : OperationalVars Unit Unit Unit Unit Unit lpVsIpInst.batteryCap
      lpVsIpInst.numIntervals ℝ}
    (hy : lpVsIpInst.IsOperationalLPFeasible 0 (lpVsIpState n) y) :
    (3 : ℝ) ≤
        2 * (∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨0, by decide⟩ t) +
          ∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t ∧
      4 * (∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨0, by decide⟩ t) +
          3 * (∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t) ≤
        3 * (n : ℝ) ∧
      0 ≤ ∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t := by
  rw [BFEPInstance.isOperationalLPFeasible_iff, BFEPInstance.operationalVars_nonneg_iff] at hy
  obtain ⟨hnn, hcons⟩ := hy
  have hbal := lpVsIpInst.sum_w_eq_sum_sub_batteryCap_mul_z hcons () ()
  have hfleet := lpVsIpInst.depotBeb_cyclic_fleet_sum_le hcons () ()
  have hcap : lpVsIpInst.batteryCap () = 2 := rfl
  have hT : (lpVsIpInst.numIntervals : ℝ) = 3 := by norm_num [lpVsIpInst]
  have hct : ∀ s, (lpVsIpInst.chargeTime () () () () s : ℝ) = 2 := fun s ↦ by
    have hs : lpVsIpInst.chargeTime () () () () s = 2 := rfl
    rw [hs]
    norm_num
  have hxp : (lpVsIpState n).depotBeb () () = n := rfl
  have hsum_w :
      ∑ s : Fin (lpVsIpInst.batteryCap ()), ∑ t : ZMod lpVsIpInst.numIntervals, y.w () () s t =
        (∑ t : ZMod lpVsIpInst.numIntervals, y.w () () ⟨0, by decide⟩ t) +
          ∑ t : ZMod lpVsIpInst.numIntervals, y.w () () ⟨1, by decide⟩ t :=
    sum_cap_two _
  have hsum_z_bal :
      ∑ s' : Fin (lpVsIpInst.batteryCap ()),
        (lpVsIpInst.batteryCap () - s'.1 : ℝ) *
          ∑ t : ZMod lpVsIpInst.numIntervals, ∑ i : Unit, ∑ k : Unit, y.z () () i k s' t =
        2 * (∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨0, by decide⟩ t) +
          ∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t := by
    rw [sum_cap_two]
    simp only [hcap, Finset.univ_unique, Finset.sum_singleton]
    norm_num
  have hsum_z_fleet :
      ∑ s : Fin (lpVsIpInst.batteryCap ()), ∑ i : Unit, ∑ k : Unit,
        ∑ t : ZMod lpVsIpInst.numIntervals,
          (lpVsIpInst.chargeTime () () i k s : ℝ) * y.z () () i k s t =
        2 * (∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨0, by decide⟩ t) +
          2 * (∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t) := by
    rw [sum_cap_two]
    simp only [Finset.univ_unique, Finset.sum_singleton, hct, ← Finset.mul_sum]
  rw [hsum_w, hsum_z_bal] at hbal
  rw [hsum_w, hsum_z_fleet, hT, hxp] at hfleet
  have hv_nonneg :
      0 ≤ ∑ s : Fin (lpVsIpInst.batteryCap () + 1),
        ∑ t : ZMod lpVsIpInst.numIntervals, y.v () () s t := by
    rw [sum_cap_three]
    simp only [sum_zmod_three]
    linarith [hnn.2.1 () () ⟨0, by decide⟩ 0, hnn.2.1 () () ⟨0, by decide⟩ 1,
      hnn.2.1 () () ⟨0, by decide⟩ 2, hnn.2.1 () () ⟨1, by decide⟩ 0,
      hnn.2.1 () () ⟨1, by decide⟩ 1, hnn.2.1 () () ⟨1, by decide⟩ 2,
      hnn.2.1 () () ⟨2, by decide⟩ 0, hnn.2.1 () () ⟨2, by decide⟩ 1,
      hnn.2.1 () () ⟨2, by decide⟩ 2]
  have hz1_nonneg :
      0 ≤ ∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t := by
    rw [sum_zmod_three]
    linarith [hnn.2.2.1 () () () () ⟨1, by decide⟩ 0,
      hnn.2.2.1 () () () () ⟨1, by decide⟩ 1,
      hnn.2.2.1 () () () () ⟨1, by decide⟩ 2]
  rw [BFEPInstance.isOperationalConstraints_def] at hcons
  have hdem_t : ∀ t : ZMod lpVsIpInst.numIntervals,
      (1 : ℝ) ≤ y.w () () ⟨0, by decide⟩ t + y.w () () ⟨1, by decide⟩ t := by
    intro t
    have ht := hcons.2.2.1 () t
    have hhat := hcons.2.2.2.2.2.2.2.2.1 () t
    have hconv0 : ((lpVsIpState n).convBus () : ℝ) = 0 := by norm_num [lpVsIpState]
    have hd1 : (lpVsIpInst.demand 0 () t : ℝ) = 1 := by dsimp [lpVsIpInst]; norm_num
    have hterm : lpVsIpInst.terminalsOf () = ∅ := rfl
    rw [hd1, hterm, Finset.sum_empty, add_zero, Finset.univ_unique, Finset.sum_singleton,
      sum_cap_two] at ht
    rw [hconv0] at hhat
    linarith
  have hdem_sum :
      (3 : ℝ) ≤
        (∑ t : ZMod lpVsIpInst.numIntervals, y.w () () ⟨0, by decide⟩ t) +
          ∑ t : ZMod lpVsIpInst.numIntervals, y.w () () ⟨1, by decide⟩ t := by
    rw [sum_zmod_three, sum_zmod_three]
    linarith [hdem_t 0, hdem_t 1, hdem_t 2]
  exact ⟨by linarith, by linarith, hz1_nonneg⟩

/-- Every LP-feasible strategic allocation for `lpVsIpInst` requires at least `2` depot BEBs. -/
theorem lpVsIp_lp_fleet_ge_two :
    ∀ {n : ℕ}
      {y : OperationalVars Unit Unit Unit Unit Unit lpVsIpInst.batteryCap
        lpVsIpInst.numIntervals ℝ},
      lpVsIpInst.IsOperationalLPFeasible 0 (lpVsIpState n) y → 2 ≤ n := by
  intro n y hy
  obtain ⟨h1, h2, hz1⟩ := lpVsIp_lp_charge_bounds hy
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by linarith
  exact Nat.cast_le.mp hn_real

/-! ### IP Infeasibility for `n ≤ 2` and Feasibility for `n = 3` -/

/-- No integer operational schedule exists on `lpVsIpInst` when the depot BEB fleet size satisfies
`n ≤ 2`. -/
theorem lpVsIp_ip_infeasible_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ¬ ∃ y, lpVsIpInst.IsOperationalFeasible 0 (lpVsIpState n) y := by
  rintro ⟨y, hy⟩
  obtain ⟨h1, h2, _⟩ := lpVsIp_lp_charge_bounds hy.toLP
  let Z0 : ℕ := ∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨0, by decide⟩ t
  let Z1 : ℕ := ∑ t : ZMod lpVsIpInst.numIntervals, y.z () () () () ⟨1, by decide⟩ t
  have hZ0 :
      (Z0 : ℝ) = ∑ t : ZMod lpVsIpInst.numIntervals, y.toReal.z () () () () ⟨0, by decide⟩ t := by
    simp only [Z0, sum_zmod_three, OperationalVars.toReal_z, Nat.cast_add]
  have hZ1 :
      (Z1 : ℝ) = ∑ t : ZMod lpVsIpInst.numIntervals, y.toReal.z () () () () ⟨1, by decide⟩ t := by
    simp only [Z1, sum_zmod_three, OperationalVars.toReal_z, Nat.cast_add]
  rw [← hZ0, ← hZ1] at h1 h2
  have h1_nat : 3 ≤ 2 * Z0 + Z1 := by exact_mod_cast h1
  have h2_nat : 4 * Z0 + 3 * Z1 ≤ 3 * n := by exact_mod_cast h2
  omega

/-- Integer operational circulation `w^0_2 = w^1_1 = z^2_0 = v^1_2 = w^2_2 = v^0_1 = z^1_1 = 1`
for `n = 3` depot BEBs. -/
@[expose] def lpVsIpInt :
    OperationalVars Unit Unit Unit Unit Unit lpVsIpInst.batteryCap
      lpVsIpInst.numIntervals ℕ where
  w := fun _ _ s t ↦
    if (s.1 = 1 ∧ t = 0) ∨ (s.1 = 0 ∧ t = 1) ∨ (s.1 = 1 ∧ t = 2) then 1 else 0
  v := fun _ _ s t ↦
    if (s.1 = 1 ∧ t = 0) ∨ (s.1 = 2 ∧ t = 1) then 1 else 0
  z := fun _ _ _ _ s t ↦
    if (s.1 = 0 ∧ t = 2) ∨ (s.1 = 1 ∧ t = 1) then 1 else 0
  wTilde := fun _ _ _ ↦ 0
  wHat := fun _ _ ↦ 0

/-- The integer circulation `lpVsIpInt` is operationally feasible for `lpVsIpState 3`. -/
theorem lpVsIpInt_feasible :
    lpVsIpInst.IsOperationalFeasible 0 (lpVsIpState 3) lpVsIpInt := by
  rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
  refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_, fun r t ↦ ?_, fun r b t ↦ ?_,
    fun r b t s hs1 hs2 ↦ ?_, fun r b t ↦ ?_, fun r b ↦ ?_, fun r _t ↦ ?_,
    fun r t ↦ ?_, fun r j _ t ↦ by simp [lpVsIpInt]⟩
  · rcases i with ⟨⟩; rcases k with ⟨⟩
    simp only [OperationalVars.toReal_z]
    have h : ∀ u : ZMod lpVsIpInst.numIntervals,
        ∑ b, ∑ r, ∑ s, ∑ l ∈ Finset.range (lpVsIpInst.chargeTime r b () () s),
          lpVsIpInt.z r b () () s (u - ((l : ℕ) : ZMod lpVsIpInst.numIntervals)) ≤
          (lpVsIpState 3).depotCharger () () := by decide
    exact_mod_cast h t
  · simp [BFEPInstance.routesOf_def, lpVsIpInst, lpVsIpState]
  · rcases r with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
    have h : ∀ u : ZMod lpVsIpInst.numIntervals,
        lpVsIpInst.demand 0 () u ≤
          (∑ b, ∑ s, lpVsIpInt.w () b s u) +
            (∑ j ∈ lpVsIpInst.terminalsOf (), lpVsIpInt.wTilde () j u) +
            lpVsIpInt.wHat () u := by decide
    exact_mod_cast h t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    have h : ∀ u : ZMod lpVsIpInst.numIntervals,
        lpVsIpInt.w () () ⟨1, by decide⟩ u + lpVsIpInt.v () () ⟨2, by decide⟩ u =
          (∑ i, ∑ k, ∑ s',
            lpVsIpInt.z () () i k s'
              (u - ((lpVsIpInst.chargeTime () () i k s' : ℕ) :
                ZMod lpVsIpInst.numIntervals))) +
            lpVsIpInt.v () () ⟨2, by decide⟩ (u - 1) := by decide
    exact_mod_cast h t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    have hs_eq : s = 1 := by
      have hs2' : s < 2 := hs2
      omega
    subst hs_eq
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    have h : ∀ u : ZMod lpVsIpInst.numIntervals,
        lpVsIpInt.w () () ⟨0, by decide⟩ u + lpVsIpInt.v () () ⟨1, by decide⟩ u +
            (∑ i, ∑ k, lpVsIpInt.z () () i k ⟨1, by decide⟩ u) =
          lpVsIpInt.w () () ⟨1, by decide⟩ (u - 1) +
            lpVsIpInt.v () () ⟨1, by decide⟩ (u - 1) := by decide
    exact_mod_cast h t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    have h : ∀ u : ZMod lpVsIpInst.numIntervals,
        (∑ i, ∑ k, lpVsIpInt.z () () i k ⟨0, by decide⟩ u) +
          lpVsIpInt.v () () ⟨0, by decide⟩ u =
          lpVsIpInt.w () () ⟨0, by decide⟩ (u - 1) +
            lpVsIpInt.v () () ⟨0, by decide⟩ (u - 1) := by decide
    exact_mod_cast h t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    exact_mod_cast (by decide :
      (∑ s, lpVsIpInt.w () () s 0) + (∑ s, lpVsIpInt.v () () s 0) +
        (∑ i, ∑ k, ∑ s, ∑ l ∈ Finset.range (lpVsIpInst.chargeTime () () i k s),
          lpVsIpInt.z () () i k s (-((l : ℕ) : ZMod lpVsIpInst.numIntervals))) ≤
        (lpVsIpState 3).depotBeb () ())
  · simp [lpVsIpInst, lpVsIpState]
  · simp [lpVsIpInt, lpVsIpState]

/-! ### Proposition 7.1: Operational LP-vs-IP Integrality Gap -/

/-- The operational subproblem can be integer-infeasible while its LP relaxation is feasible for the
same strategically feasible solution; in particular, the minimum feasible fleet size can be `50%`
larger (`3` vs. `2`) in the integer model than in its LP relaxation. -/
theorem prop_lp_vs_ip :
    ∃ (inst : BFEPInstance Unit Unit Unit Unit Unit)
      (p : Fin inst.numPeriods)
      (xp : ℕ → StrategicState Unit Unit Unit Unit Unit),
      (∀ n, (xp n).depotBeb () () = n ∧ (xp n).onRouteBeb () = 0 ∧ (xp n).convBus () = 0 ∧
        (xp n).depotCharger = (xp 0).depotCharger ∧ (xp n).termCharger = (xp 0).termCharger) ∧
      (∀ n, inst.IsStrategicFeasible (fun _ ↦ xp n)) ∧
      (∃ yLP, inst.IsOperationalLPFeasible p (xp 2) yLP) ∧
      (∀ n yLP, inst.IsOperationalLPFeasible p (xp n) yLP → 2 ≤ n) ∧
      (∀ n ≤ 2, ¬ ∃ yInt, inst.IsOperationalFeasible p (xp n) yInt) ∧
      (∃ yInt, inst.IsOperationalFeasible p (xp 3) yInt) :=
  ⟨lpVsIpInst, 0, lpVsIpState, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    lpVsIpState_strategicFeasible, ⟨lpVsIpLP, lpVsIpLP_feasible⟩,
    fun _ _ hy ↦ lpVsIp_lp_fleet_ge_two hy, fun _ hn ↦ lpVsIp_ip_infeasible_of_le_two hn,
    ⟨lpVsIpInt, lpVsIpInt_feasible⟩⟩

end Papers.arxiv_2508_05863
