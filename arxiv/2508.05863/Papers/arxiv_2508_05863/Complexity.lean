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

public import PaperLib.Computability.Complexity.SetCover
public import Papers.arxiv_2508_05863.ComplexityDefs
public import Papers.arxiv_2508_05863.ComplexityEncoding

import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strong NP-Hardness of the Bus Fleet Electrification Problem (Remark 3.1)

Formalizes the strong NP-hardness reductions referenced in Remark 3.1 of Legault, Cabral, and Sun
(`arXiv:2508.05863v3`) via
polynomial-time many-one reductions from the Set Cover decision problem `setCoverLanguage` into
the unary-encoded BFEP decision languages `bfepOnRouteLanguage`, `bfepDepotLanguage`, and
`bfepDecisionLanguage`.

## Main declarations

- `setCoverToOnRouteBFEP`, `setCoverToOnRouteBFEP_mem_iff`,
  `computableInPolyTime_setCoverToOnRouteBFEP`, `prop_np_hard_route`.
- `setCoverToDepotBFEP`, `setCoverToDepotBFEP_mem_iff`,
  `computableInPolyTime_setCoverToDepotBFEP`, `prop_np_hard_depot`.
- `bfepDecisionLanguage_isStronglyNPHard`.

## Source correspondence

- `main_revision_arxiv.tex:355-357` (Remark 3.1): proves the
  strong NP-hardness reductions referenced in Remark 3.1 for both the one-period, one-interval,
  on-route-BEB-only BFEP (`prop_np_hard_route`) and the one-period, depot-BEB-only BFEP
  (`prop_np_hard_depot`), as well as the unrestricted BFEP
  (`bfepDecisionLanguage_isStronglyNPHard`).
-/

public section

namespace Papers.arxiv_2508_05863

open Computability
open scoped BFEPInstance
open scoped Papers.arxiv_2508_05863

/-! ### Private List, Modular-Arithmetic, and Polynomial-Time Helpers -/

private lemma map_finRange_const {n : ℕ} {α : Type*} (x : α) :
    (List.finRange n).map (fun _ ↦ x) = List.replicate n x := by simp [List.map_const']

private lemma flatMap_finRange_nil {n : ℕ} {α : Type*} :
    (List.finRange n).flatMap (fun _ ↦ ([] : List α)) = [] := by simp

private lemma flatMap_finRange_one {α : Type*} (f : Fin 1 → List α) :
    (List.finRange 1).flatMap f = f 0 := by simp [List.finRange]

private lemma flatMap_finRange_singleton {n : ℕ} {α : Type*} (x : α) :
    (List.finRange n).flatMap (fun _ ↦ [x]) = List.replicate n x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    simpa [Function.comp_def, List.replicate_succ] using ih

private lemma flatMap_finRange_replicate {n m : ℕ} {α : Type*} (x : α) :
    (List.finRange n).flatMap (fun _ ↦ List.replicate m x) = List.replicate (n * m) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    change List.replicate m x ++ (List.finRange k).flatMap (fun _ ↦ List.replicate m x) = _
    rw [ih, Nat.succ_mul, Nat.add_comm, List.replicate_add]

private lemma map_finRange_eq_range {n : ℕ} {β : Type*} (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact h ⟨i, by simpa using hi⟩

private lemma flatMap_finRange_eq_range {n : ℕ} {β : Type*} (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g :=
  congrArg List.flatten (map_finRange_eq_range f g h)

private lemma map_finRange_succ_zero_one (n : ℕ) :
    (List.finRange (n + 1)).map (fun t : Fin (n + 1) ↦ if t.1 = 0 then 1 else 0) =
      1 :: List.replicate n 0 := by
  rw [List.finRange_succ, List.map_cons, List.map_map]
  simp only [Fin.val_zero, ↓reduceIte, Function.comp_def, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, map_finRange_const]

private lemma zmod_sub_one_val {n : ℕ} (t : ZMod (n + 1)) :
    (t - 1).val = if t.val = 0 then n else t.val - 1 := by
  have hlt : t.val < n + 1 := ZMod.val_lt t
  split_ifs with h0
  · have ht : t = 0 := by rw [← ZMod.natCast_zmod_val t, h0]; simp
    have hsub : (0 : ZMod (n + 1)) - 1 = (n : ZMod (n + 1)) :=
      sub_eq_of_eq_add' (by simp [add_comm])
    rw [ht, hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · have hsub : t - 1 = ((t.val - 1 : ℕ) : ZMod (n + 1)) := by
      have h1 : ((t.val - 1 + 1 : ℕ) : ZMod (n + 1)) = t := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ZMod.natCast_zmod_val]
      push_cast at h1; exact sub_eq_of_eq_add h1.symm
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma poly_sc_numElems :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numElems) :=
  (computableInPolyTime_fst encodeSetCover unaryUnit).comp computableInPolyTime_numElems_setCover

private lemma poly_sc_numSets :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numSets) :=
  (computableInPolyTime_fst encodeSetCover unaryUnit).comp computableInPolyTime_numSets_setCover

private lemma poly_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ f a + g a) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma poly_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ f a * g a) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma poly_min {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ min (f a) (g a)) :=
  (((hf.prodMk hg).comp computableInPolyTime_le_unary).ite hf hg).of_eq fun a ↦ by
    by_cases h : f a ≤ g a <;> simp [h, le_of_not_ge]

private lemma poly_max {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ max (f a) (g a)) :=
  (((hf.prodMk hg).comp computableInPolyTime_le_unary).ite hg hf).of_eq fun a ↦ by
    by_cases h : f a ≤ g a <;> simp [h, le_of_not_ge]

private lemma poly_sc_mem :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeSetCoverDecision unaryUnit) unaryUnit) encodeBool
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦
        decide (q.2 < q.1.1.1.numSets) &&
          (decide (q.1.2 < q.1.1.1.numElems) &&
            (setCoverBits q.1.1.1).getD (q.2 * q.1.1.1.numElems + q.1.2) false)) := by
  let enc1 := encodeProdList encodeSetCoverDecision unaryUnit
  have hH := ((computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_fst encodeSetCoverDecision unaryUnit)).comp
    (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hr := (computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_snd encodeSetCoverDecision unaryUnit)
  exact ((hH.prodMk (computableInPolyTime_snd enc1 unaryUnit)).prodMk hr).comp
    computableInPolyTime_mem_setCover

private lemma singlePeriod_bfepTotalCost_eq
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) (hP : inst.numPeriods = 1) (hdisc : inst.discountFactor = 1)
    (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.bfepTotalCost x =
      (inst.periodInvestCost x ⟨0, by omega⟩ : EReal) +
      (inst.maintCost ⟨0, by omega⟩ (x ⟨0, by omega⟩).toRealVec : EReal) +
      inst.operationalValue ⟨0, by omega⟩ (x ⟨0, by omega⟩) := by
  rw [BFEPInstance.bfepTotalCost_def]
  have huniv : (Finset.univ : Finset (Fin inst.numPeriods)) = {⟨0, by omega⟩} := by
    ext p; simp [Fin.ext_iff]; omega
  rw [huniv, Finset.sum_singleton, hdisc, BFEPInstance.periodOperCost_def]; simp [add_assoc]

private lemma singlePeriod_invest_le_of_totalCost_le
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) (hP : inst.numPeriods = 1) (hdisc : inst.discountFactor = 1)
    {x : StrategicPlan R B I J K inst.numPeriods} {b : ℕ}
    (hmaint : inst.maintCost ⟨0, by omega⟩ (x ⟨0, by omega⟩).toRealVec = 0)
    (hcost : inst.bfepTotalCost x ≤ (b : EReal)) :
    inst.periodInvestCost x ⟨0, by omega⟩ ≤ (b : ℝ) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_natCast]
  have hQ0 := inst.operationalValue_nonneg ⟨0, by omega⟩ (x ⟨0, by omega⟩)
  calc (inst.periodInvestCost x ⟨0, by omega⟩ : EReal)
      = (inst.periodInvestCost x ⟨0, by omega⟩ : EReal) + (0 : EReal) + (0 : EReal) := by simp
    _ ≤ (inst.periodInvestCost x ⟨0, by omega⟩ : EReal) +
          (inst.maintCost ⟨0, by omega⟩ (x ⟨0, by omega⟩).toRealVec : EReal) +
          inst.operationalValue ⟨0, by omega⟩ (x ⟨0, by omega⟩) := by
        rw [hmaint]; exact add_le_add le_rfl hQ0
    _ = inst.bfepTotalCost x := (singlePeriod_bfepTotalCost_eq inst hP hdisc x).symm
    _ ≤ (b : EReal) := hcost

private lemma singlePeriod_totalCost_le_of_operCost_zero
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) (hP : inst.numPeriods = 1) (hdisc : inst.discountFactor = 1)
    {x : StrategicPlan R B I J K inst.numPeriods} {b : ℕ}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hmaint : inst.maintCost ⟨0, by omega⟩ (x ⟨0, by omega⟩).toRealVec = 0)
    (hy : inst.IsOperationalFeasible ⟨0, by omega⟩ (x ⟨0, by omega⟩) y)
    (hop0 : inst.operationalCost ⟨0, by omega⟩ y.toReal = 0)
    (hinv : inst.periodInvestCost x ⟨0, by omega⟩ ≤ (b : ℝ)) :
    inst.bfepTotalCost x ≤ (b : EReal) := by
  rw [singlePeriod_bfepTotalCost_eq inst hP hdisc x, hmaint]
  have hQ0 : inst.operationalValue ⟨0, by omega⟩ (x ⟨0, by omega⟩) ≤ (0 : EReal) :=
    le_trans (inst.operationalValue_le_cost hy) (by rw [hop0]; rfl)
  have hb : (inst.periodInvestCost x ⟨0, by omega⟩ : EReal) ≤ (b : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_le_coe_iff]; exact hinv
  exact le_trans (add_le_add le_rfl hQ0) (by simpa using hb)

private lemma wHat_eq_zero_of_retireCap_zero
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K) {p : Fin inst.numPeriods}
    {x : StrategicPlan R B I J K inst.numPeriods}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hx : inst.IsStrategicFeasible x) (hy : inst.IsOperationalFeasible p (x p) y)
    (hret : inst.retireCap p = 0) (r : R) (t : ZMod inst.numIntervals) :
    y.wHat r t = 0 := by
  have hconv : (x p).convBus r = 0 := by
    have hsum := hx.convBus_sum_le_retireCap p
    have hle : (x p).convBus r ≤ ∑ r' : R, (x p).convBus r' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega
  rw [inst.isOperationalFeasible_iff, inst.isOperationalConstraints_def] at hy
  have hle : (y.wHat r t : ℝ) ≤ ((x p).convBus r : ℝ) := by
    simpa [OperationalVars.toReal_wHat] using hy.2.2.2.2.2.2.2.2.1 r t
  rw [hconv, Nat.cast_zero] at hle
  exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)

local infixl:65 " ++ₚ " => computableInPolyTime_append_bool

/-! ### Strong NP-Hardness with Only On-Route BEBs (Remark 3.1) -/

/-- Set-cover reduction constructing a single-period, single-interval, on-route-BEB-only BFEP
decision instance. -/
@[expose] def setCoverToOnRouteBFEP (I : SetCoverDecisionInstance) : BFEPDecisionInstance :=
  let H := I.1; let k := I.2; let n := H.numElems; let m := H.numSets
  { numPeriods := 1, numIntervals := 1, numRoutes := n, numBebTypes := 0, numDepots := 0,
    numTerminals := m, numChargerTypes := 0, fastSharing := max n 1, bound := min k m,
    batteryCap := Fin.elim0, terminalsOf := fun r ↦ Finset.univ.filter fun j ↦ r ∈ H.sets j,
    chargeTime := fun _ b ↦ b.elim0, demand := fun _ _ _ ↦ 1,
    initialState :=
      { depotCharger := fun i ↦ i.elim0, termCharger := fun _ ↦ 0,
        depotBeb := fun _ b ↦ b.elim0, onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 1 },
    investBudget := fun _ ↦ m, bebTarget := fun _ ↦ 0, retireCap := fun _ ↦ 0,
    depotCap := Fin.elim0, terminalCap := fun _ ↦ 1,
    investCostWeight := fun _ idx ↦ match idx with | .inr (.inl _) => 1 | _ => 0,
    maintCostWeight := fun _ _ ↦ 0, serviceCost := fun _ _ b ↦ b.elim0,
    idleCost := fun _ _ b ↦ b.elim0, chargeCost := fun _ _ b ↦ b.elim0,
    onRouteCost := fun _ _ _ _ ↦ 0, convCost := fun _ _ _ ↦ 0 }

lemma setCoverToOnRouteBFEP_isWellFormed (I : SetCoverDecisionInstance) :
    (setCoverToOnRouteBFEP I).IsWellFormed :=
  BFEPDecisionInstance.isWellFormed_iff.mpr
    ⟨Nat.one_pos, Nat.one_pos, lt_of_lt_of_le Nat.one_pos (le_max_right _ _),
      fun b ↦ b.elim0, fun _ b ↦ b.elim0⟩

lemma setCoverToOnRouteBFEP_regime (I : SetCoverDecisionInstance) :
    (setCoverToOnRouteBFEP I).IsOnePeriod ∧
    (setCoverToOnRouteBFEP I).IsOneInterval ∧
    (setCoverToOnRouteBFEP I).IsOnlyOnRouteBEB := by
  simp [setCoverToOnRouteBFEP]

private lemma onRoute_periodInvestCost (I : SetCoverDecisionInstance)
    (x : StrategicPlan (Fin (setCoverToOnRouteBFEP I).numRoutes)
      (Fin (setCoverToOnRouteBFEP I).numBebTypes) (Fin (setCoverToOnRouteBFEP I).numDepots)
      (Fin (setCoverToOnRouteBFEP I).numTerminals)
      (Fin (setCoverToOnRouteBFEP I).numChargerTypes)
      ((setCoverToOnRouteBFEP I).toBFEPInstance
        (setCoverToOnRouteBFEP_isWellFormed I)).numPeriods) :
    ((setCoverToOnRouteBFEP I).toBFEPInstance
      (setCoverToOnRouteBFEP_isWellFormed I)).periodInvestCost x ⟨0, Nat.one_pos⟩ =
      ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals,
        ((x ⟨0, Nat.one_pos⟩).termCharger j : ℝ) := by
  let inst := (setCoverToOnRouteBFEP I).toBFEPInstance (setCoverToOnRouteBFEP_isWellFormed I)
  have hprev : inst.prevState x ⟨0, Nat.one_pos⟩ = inst.initialState :=
    inst.prevState_zero x Nat.one_pos
  rw [BFEPInstance.periodInvestCost_apply, hprev]
  change weightedSumLinearMap ((setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩)
    ((x ⟨0, Nat.one_pos⟩).toRealVec - (setCoverToOnRouteBFEP I).initialState.toRealVec) = _
  rw [weightedSumLinearMap_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsum_i : (∑ i : Fin (setCoverToOnRouteBFEP I).numDepots,
      ∑ k : Fin (setCoverToOnRouteBFEP I).numChargerTypes,
        ((setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩ (.inl (i, k)) : ℝ) *
          ((x ⟨0, Nat.one_pos⟩).toRealVec -
            (setCoverToOnRouteBFEP I).initialState.toRealVec) (.inl (i, k))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
  have hsum_rb : (∑ r : Fin (setCoverToOnRouteBFEP I).numRoutes,
      ∑ b : Fin (setCoverToOnRouteBFEP I).numBebTypes,
        ((setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
            (.inr (.inr (.inl (r, b)))) : ℝ) *
          ((x ⟨0, Nat.one_pos⟩).toRealVec -
            (setCoverToOnRouteBFEP I).initialState.toRealVec) (.inr (.inr (.inl (r, b))))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ Fin.elim0 b
  have hsum_or : (∑ r : Fin (setCoverToOnRouteBFEP I).numRoutes,
      ((setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inl r)))) : ℝ) *
        ((x ⟨0, Nat.one_pos⟩).toRealVec -
          (setCoverToOnRouteBFEP I).initialState.toRealVec) (.inr (.inr (.inr (.inl r))))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hw0 : (setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inl r)))) = 0 := rfl
      rw [hw0, Nat.cast_zero, zero_mul]
  have hsum_cv : (∑ r : Fin (setCoverToOnRouteBFEP I).numRoutes,
      ((setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inr r)))) : ℝ) *
        ((x ⟨0, Nat.one_pos⟩).toRealVec -
          (setCoverToOnRouteBFEP I).initialState.toRealVec) (.inr (.inr (.inr (.inr r))))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hw0 : (setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inr r)))) = 0 := rfl
      rw [hw0, Nat.cast_zero, zero_mul]
  rw [hsum_i, hsum_rb, hsum_or, hsum_cv, zero_add, add_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw1 : (setCoverToOnRouteBFEP I).investCostWeight ⟨0, Nat.one_pos⟩ (.inr (.inl j)) = 1 := rfl
  have hinit : (setCoverToOnRouteBFEP I).initialState.termCharger j = 0 := rfl
  simp [Pi.sub_apply, StrategicState.toRealVec_termCharger, hw1, hinit]

private lemma onRoute_maintCost (I : SetCoverDecisionInstance)
    (xp : StrategicState (Fin (setCoverToOnRouteBFEP I).numRoutes)
      (Fin (setCoverToOnRouteBFEP I).numBebTypes) (Fin (setCoverToOnRouteBFEP I).numDepots)
      (Fin (setCoverToOnRouteBFEP I).numTerminals)
      (Fin (setCoverToOnRouteBFEP I).numChargerTypes)) :
    ((setCoverToOnRouteBFEP I).toBFEPInstance
      (setCoverToOnRouteBFEP_isWellFormed I)).maintCost ⟨0, Nat.one_pos⟩ xp.toRealVec = 0 := by
  change weightedSumLinearMap ((setCoverToOnRouteBFEP I).maintCostWeight ⟨0, Nat.one_pos⟩)
      xp.toRealVec = 0
  rw [weightedSumLinearMap_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    have h0 : (setCoverToOnRouteBFEP I).maintCostWeight ⟨0, Nat.one_pos⟩ idx = 0 := rfl
    rw [h0, Nat.cast_zero, zero_mul]

private lemma onRoute_operationalCost (I : SetCoverDecisionInstance)
    (y : OperationalVars (Fin (setCoverToOnRouteBFEP I).numRoutes)
      (Fin (setCoverToOnRouteBFEP I).numBebTypes) (Fin (setCoverToOnRouteBFEP I).numDepots)
      (Fin (setCoverToOnRouteBFEP I).numTerminals)
      (Fin (setCoverToOnRouteBFEP I).numChargerTypes)
      ((setCoverToOnRouteBFEP I).toBFEPInstance
        (setCoverToOnRouteBFEP_isWellFormed I)).batteryCap
      ((setCoverToOnRouteBFEP I).toBFEPInstance
        (setCoverToOnRouteBFEP_isWellFormed I)).numIntervals ℝ) :
    ((setCoverToOnRouteBFEP I).toBFEPInstance
      (setCoverToOnRouteBFEP_isWellFormed I)).operationalCost ⟨0, Nat.one_pos⟩ y = 0 := by
  let inst := (setCoverToOnRouteBFEP I).toBFEPInstance (setCoverToOnRouteBFEP_isWellFormed I)
  have : NeZero inst.numIntervals := inst.neZero_numIntervals
  rw [BFEPInstance.operationalCost_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hs1 : ∑ b : Fin (setCoverToOnRouteBFEP I).numBebTypes, ∑ s : Fin (inst.batteryCap b),
      ∑ t : ZMod inst.numIntervals, inst.serviceCost ⟨0, Nat.one_pos⟩ r b s t * y.w r b s t = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Fin.elim0 b
  have hs2 : ∑ b : Fin (setCoverToOnRouteBFEP I).numBebTypes, ∑ s : Fin (inst.batteryCap b + 1),
      ∑ t : ZMod inst.numIntervals, inst.idleCost ⟨0, Nat.one_pos⟩ r b s t * y.v r b s t = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Fin.elim0 b
  have hs3 : ∑ b : Fin (setCoverToOnRouteBFEP I).numBebTypes,
      ∑ i : Fin (setCoverToOnRouteBFEP I).numDepots,
      ∑ k : Fin (setCoverToOnRouteBFEP I).numChargerTypes, ∑ s : Fin (inst.batteryCap b),
      ∑ t : ZMod inst.numIntervals,
        inst.chargeCost ⟨0, Nat.one_pos⟩ r b i k s t * y.z r b i k s t = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Fin.elim0 b
  have hs4 : ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
      inst.onRouteCost ⟨0, Nat.one_pos⟩ r j t * y.wTilde r j t = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t _ ↦ by
      have hz : inst.onRouteCost ⟨0, Nat.one_pos⟩ r j t = 0 := Nat.cast_zero
      rw [hz, zero_mul]
  have hs5 : ∑ t : ZMod inst.numIntervals, inst.convCost ⟨0, Nat.one_pos⟩ r t * y.wHat r t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      have hz : inst.convCost ⟨0, Nat.one_pos⟩ r t = 0 := Nat.cast_zero
      rw [hz, zero_mul]
  change _ + _ + _ + _ + _ = 0
  rw [hs1, hs2, hs3, hs4, hs5]; ring

/-- Equivalence between `setCoverLanguage` and membership of `setCoverToOnRouteBFEP I` in
`bfepDecisionLanguage`. -/
theorem setCoverToOnRouteBFEP_mem_decision_iff (I : SetCoverDecisionInstance) :
    setCoverToOnRouteBFEP I ∈ bfepDecisionLanguage ↔ I ∈ setCoverLanguage := by
  have hwf : (setCoverToOnRouteBFEP I).IsWellFormed := setCoverToOnRouteBFEP_isWellFormed I
  let inst := (setCoverToOnRouteBFEP I).toBFEPInstance hwf
  have : NeZero inst.numIntervals := inst.neZero_numIntervals
  have hP : inst.numPeriods = 1 := rfl
  let p0 : Fin inst.numPeriods := ⟨0, Nat.one_pos⟩
  constructor
  · intro hd
    obtain ⟨h', x, hx, hcost, hoper⟩ := mem_bfepDecisionLanguage_imp_exists_operationalFeasible hd
    cases Subsingleton.elim h' hwf
    obtain ⟨y, hy⟩ := hoper p0
    have hsum_nat : ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals, (x p0).termCharger j ≤
        min I.2 I.1.numSets := by
      have hreal := singlePeriod_invest_le_of_totalCost_le inst rfl rfl
        (onRoute_maintCost I (x p0)) hcost
      have hinv := onRoute_periodInvestCost I x
      have hbd : ((setCoverToOnRouteBFEP I).bound : ℝ) = ((min I.2 I.1.numSets : ℕ) : ℝ) := rfl
      rw [hbd] at hreal
      exact_mod_cast (hinv ▸ hreal :
        ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals, ((x p0).termCharger j : ℝ) ≤ _)
    let C : Finset (Fin I.1.numSets) := Finset.univ.filter fun j ↦
      0 < (x p0).termCharger ⟨j.1, j.2⟩
    refine mem_setCoverLanguage_iff.mpr ⟨C, ?_, ?_⟩
    · intro r
      let r' : Fin (setCoverToOnRouteBFEP I).numRoutes := ⟨r.1, r.2⟩
      have hwHat0 : y.wHat r' 0 = 0 := wHat_eq_zero_of_retireCap_zero inst hx hy rfl r' 0
      have hyc := (inst.isOperationalConstraints_def p0 (x p0) y.toReal) ▸
        (inst.isOperationalFeasible_iff.mp hy)
      have hdem : (1 : ℝ) ≤ ∑ j ∈ inst.terminalsOf r', (y.wTilde r' j 0 : ℝ) := by
        have hd0 := hyc.2.2.1 r' 0
        have hdem1 : (inst.demand p0 r' 0 : ℝ) = 1 := Nat.cast_one
        rw [hdem1, OperationalVars.toReal_wHat, hwHat0, Nat.cast_zero, add_zero] at hd0
        have hw0 : (∑ b : Fin (setCoverToOnRouteBFEP I).numBebTypes,
            ∑ s : Fin (inst.batteryCap b), y.toReal.w r' b s 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ b.elim0
        rw [hw0, zero_add] at hd0
        simpa [OperationalVars.toReal_wTilde] using hd0
      have hexj : ∃ j ∈ inst.terminalsOf r', 0 < y.wTilde r' j 0 := by
        by_contra hall; push Not at hall
        have hzero : ∑ j ∈ inst.terminalsOf r', (y.wTilde r' j 0 : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [Nat.eq_zero_of_le_zero (hall j hj)]
        linarith
      obtain ⟨j, hj_term, hj_pos⟩ := hexj
      let j₀ : Fin I.1.numSets := ⟨j.1, j.2⟩
      have hr_mem : r ∈ I.1.sets j₀ := by
        have hj' : j₀ ∈ Finset.univ.filter (fun j' ↦ r ∈ I.1.sets j') := hj_term
        exact (Finset.mem_filter.mp hj').2
      have hle_sum : (y.wTilde r' j 0 : ℝ) ≤ ∑ q ∈ inst.routesOf j, (y.wTilde q j 0 : ℝ) :=
        Finset.single_le_sum (f := fun q ↦ (y.wTilde q j 0 : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (inst.mem_routesOf_iff.mpr hj_term)
      have htc_pos : 0 < (x p0).termCharger j := by
        have hcap := hyc.2.1 j 0
        simp_rw [OperationalVars.toReal_wTilde] at hcap
        have hpos : (0 : ℝ) < inst.fastSharing * ((x p0).termCharger j : ℝ) :=
          lt_of_lt_of_le (Nat.cast_pos.mpr hj_pos) (le_trans hle_sum hcap)
        exact_mod_cast pos_of_mul_pos_right hpos (le_of_lt inst.fastSharing_pos)
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, htc_pos⟩, hr_mem⟩
    · have hsum_eq : ∑ j : Fin I.1.numSets, (x p0).termCharger ⟨j.1, j.2⟩ =
          ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals, (x p0).termCharger j := rfl
      calc C.card = ∑ _j ∈ C, 1 := by simp
        _ ≤ ∑ j ∈ C, (x p0).termCharger ⟨j.1, j.2⟩ :=
          Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin I.1.numSets, (x p0).termCharger ⟨j.1, j.2⟩ :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals, (x p0).termCharger j := hsum_eq
        _ ≤ min I.2 I.1.numSets := hsum_nat
        _ ≤ I.2 := min_le_left _ _
  · intro hSC
    obtain ⟨C, hC, hcard⟩ := mem_setCoverLanguage_iff.mp hSC
    have hcard_m : C.card ≤ I.1.numSets := by simpa using Finset.card_le_univ C
    let x : StrategicPlan (Fin (setCoverToOnRouteBFEP I).numRoutes)
        (Fin (setCoverToOnRouteBFEP I).numBebTypes) (Fin (setCoverToOnRouteBFEP I).numDepots)
        (Fin (setCoverToOnRouteBFEP I).numTerminals)
        (Fin (setCoverToOnRouteBFEP I).numChargerTypes) inst.numPeriods :=
      fun _ ↦
        { depotCharger := fun i ↦ i.elim0,
          termCharger := fun j ↦ if (⟨j.1, j.2⟩ : Fin I.1.numSets) ∈ C then 1 else 0,
          depotBeb := fun _ b ↦ b.elim0, onRouteBeb := fun _ ↦ 1, convBus := fun _ ↦ 0 }
    have hinv : inst.periodInvestCost x p0 = (C.card : ℝ) := by
      refine (onRoute_periodInvestCost I x).trans ?_
      have hs : ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals,
          ((if (⟨j.1, j.2⟩ : Fin I.1.numSets) ∈ C then 1 else 0 : ℕ) : ℝ) =
          ∑ j : Fin I.1.numSets, (if j ∈ C then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hj : (⟨j.1, j.2⟩ : Fin I.1.numSets) = j := Fin.ext rfl
          rw [hj]; split_ifs <;> norm_num
      dsimp only [x]; rw [hs]; simp
    have hx : inst.IsStrategicFeasible x := (inst.isStrategicFeasible_iff).mpr fun p ↦ by
      have hp : p = p0 := Fin.ext (by have : p.1 < 1 := hP ▸ p.2; omega)
      subst hp
      refine ⟨le_trans (le_of_eq hinv) ?_,
        fun i ↦ Fin.elim0 i, fun _ ↦ ?_, fun b ↦ Fin.elim0 b, ?_, ?_, Nat.zero_le _, ?_,
        fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
      · change (C.card : ℝ) ≤ ((setCoverToOnRouteBFEP I).investBudget p0 : ℝ)
        exact_mod_cast hcard_m
      · rw [inst.prevState_zero x Nat.one_pos]; exact Nat.zero_le _
      · rw [inst.prevState_zero x Nat.one_pos]
        exact Finset.sum_le_sum fun r _ ↦ by
          change (setCoverToOnRouteBFEP I).initialState.onRouteBeb r ≤ (x p0).onRouteBeb r
          simp [x, setCoverToOnRouteBFEP]
      · rw [inst.prevState_zero x Nat.one_pos]
        exact Finset.sum_le_sum fun r _ ↦ by
          change (x p0).convBus r ≤ (setCoverToOnRouteBFEP I).initialState.convBus r
          simp [x, setCoverToOnRouteBFEP]
      · change ∑ r : Fin (setCoverToOnRouteBFEP I).numRoutes, (x p0).convBus r ≤
            (setCoverToOnRouteBFEP I).retireCap p0
        rw [Finset.sum_eq_zero fun _ _ ↦ rfl]; exact Nat.zero_le _
      · change (x p0).termCharger j ≤ (setCoverToOnRouteBFEP I).terminalCap j
        dsimp [x, setCoverToOnRouteBFEP]; split_ifs <;> omega
    let pick : Fin I.1.numElems → Fin I.1.numSets := fun r ↦ Classical.choose (hC r)
    have hpick_mem : ∀ r, pick r ∈ C := fun r ↦ (Classical.choose_spec (hC r)).1
    have hpick_cov : ∀ r, r ∈ I.1.sets (pick r) := fun r ↦ (Classical.choose_spec (hC r)).2
    let y : OperationalVars (Fin (setCoverToOnRouteBFEP I).numRoutes)
        (Fin (setCoverToOnRouteBFEP I).numBebTypes) (Fin (setCoverToOnRouteBFEP I).numDepots)
        (Fin (setCoverToOnRouteBFEP I).numTerminals)
        (Fin (setCoverToOnRouteBFEP I).numChargerTypes) inst.batteryCap inst.numIntervals ℕ :=
      { w := fun _ b ↦ b.elim0, v := fun _ b ↦ b.elim0, z := fun _ b ↦ b.elim0,
        wTilde := fun r j _ ↦ if j.1 = (pick ⟨r.1, r.2⟩).1 then 1 else 0,
        wHat := fun _ _ ↦ 0 }
    have hy : inst.IsOperationalFeasible p0 (x p0) y :=
      (inst.isOperationalFeasible_iff).mpr <|
      (inst.isOperationalConstraints_def p0 (x p0) y.toReal).mpr <| by
      refine ⟨fun i ↦ Fin.elim0 i, ?_, ?_, fun _ b ↦ Fin.elim0 b, fun _ b ↦ Fin.elim0 b,
        fun _ b ↦ Fin.elim0 b, fun _ b ↦ Fin.elim0 b, ?_,
        fun _ _ ↦ by simp [y, x], ?_⟩
      · intro j t
        simp_rw [OperationalVars.toReal_wTilde]
        let j₀ : Fin I.1.numSets := ⟨j.1, j.2⟩
        by_cases hjC : j₀ ∈ C
        · have hle1 : ∑ r ∈ inst.routesOf j, (y.wTilde r j t : ℝ) ≤
              ∑ _r : Fin (setCoverToOnRouteBFEP I).numRoutes, (1 : ℝ) :=
            le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _)
              (Finset.sum_le_sum fun r _ ↦ by dsimp [y]; split_ifs <;> norm_num)
          have hcardR : (∑ _r : Fin (setCoverToOnRouteBFEP I).numRoutes, (1 : ℝ)) =
              (I.1.numElems : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
            rfl
          have hle2 : (I.1.numElems : ℝ) ≤ (max I.1.numElems 1 : ℕ) := by
            exact_mod_cast le_max_left I.1.numElems 1
          have hfs : inst.fastSharing * ((x p0).termCharger j : ℝ) = (max I.1.numElems 1 : ℕ) := by
            have hx1 : (x p0).termCharger j = 1 := by simp [x, j₀, hjC]
            have hfs' : inst.fastSharing = ((max I.1.numElems 1 : ℕ) : ℝ) := rfl
            rw [hx1, Nat.cast_one, mul_one, hfs']
          rw [hfs]; linarith
        · have hzero : ∑ r ∈ inst.routesOf j, (y.wTilde r j t : ℝ) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              have hne : j.1 ≠ (pick ⟨r.1, r.2⟩).1 := fun h ↦
                hjC ((Fin.ext h : j₀ = pick ⟨r.1, r.2⟩) ▸ hpick_mem ⟨r.1, r.2⟩)
              simp [y, hne]
          have hx0 : (x p0).termCharger j = 0 := by simp [x, j₀, hjC]
          rw [hzero, hx0, Nat.cast_zero, mul_zero]
      · intro r t
        let r₀ : Fin I.1.numElems := ⟨r.1, r.2⟩
        let pj : Fin (setCoverToOnRouteBFEP I).numTerminals := ⟨(pick r₀).1, (pick r₀).2⟩
        have hmem : pj ∈ inst.terminalsOf r := by
          have hr₀ : r₀ ∈ I.1.sets (pick r₀) := hpick_cov r₀
          change pick r₀ ∈ Finset.univ.filter (fun j' ↦ r₀ ∈ I.1.sets j')
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩
        have h1le : (1 : ℝ) ≤ ∑ j ∈ inst.terminalsOf r, (y.wTilde r j t : ℝ) :=
          le_trans (by simp [y, pj, r₀]) (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem)
        have hw0 : (∑ b : Fin (setCoverToOnRouteBFEP I).numBebTypes,
            ∑ s : Fin (inst.batteryCap b), y.toReal.w r b s t) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ b.elim0
        have hdem1 : (inst.demand p0 r t : ℝ) = 1 := Nat.cast_one
        rw [hdem1, hw0, zero_add, OperationalVars.toReal_wHat]
        simp_rw [OperationalVars.toReal_wTilde]
        linarith [show (0 : ℝ) ≤ (y.wHat r t : ℝ) from Nat.cast_nonneg _]
      · intro r t
        simp_rw [OperationalVars.toReal_wTilde]
        let pj : Fin (setCoverToOnRouteBFEP I).numTerminals :=
          ⟨(pick ⟨r.1, r.2⟩).1, (pick ⟨r.1, r.2⟩).2⟩
        have hsum_le : ∑ j ∈ inst.terminalsOf r, (y.wTilde r j t : ℝ) ≤
            ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals, (y.wTilde r j t : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        have hsum_univ : ∑ j : Fin (setCoverToOnRouteBFEP I).numTerminals,
            (y.wTilde r j t : ℝ) = 1 := by
          rw [Finset.sum_eq_single pj]
          · simp [y, pj]
          · intro j _ hne
            have hne1 : j.1 ≠ (pick ⟨r.1, r.2⟩).1 := fun h ↦ hne (Fin.ext h)
            simp [y, hne1]
          · intro habs; exact absurd (Finset.mem_univ pj) habs
        have h1 : ((x p0).onRouteBeb r : ℝ) = 1 := by simp [x]
        rw [h1, ← hsum_univ]
        exact hsum_le
      · intro r j hj t
        have hne : j.1 ≠ (pick ⟨r.1, r.2⟩).1 := fun h ↦ hj (by
          let r₀ : Fin I.1.numElems := ⟨r.1, r.2⟩
          let j₀ : Fin I.1.numSets := ⟨j.1, j.2⟩
          change j₀ ∈ Finset.univ.filter (fun j' ↦ r₀ ∈ I.1.sets j')
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ?_⟩
          have hcov := hpick_cov r₀
          rwa [show pick r₀ = j₀ from Fin.ext h.symm] at hcov)
        rw [OperationalVars.toReal_wTilde]; simp [y, hne]
    rw [mem_bfepDecisionLanguage_iff]
    refine ⟨hwf, x, hx, singlePeriod_totalCost_le_of_operCost_zero inst rfl rfl
      (onRoute_maintCost I (x p0)) hy (onRoute_operationalCost I y.toReal) ?_⟩
    have hbd : ((setCoverToOnRouteBFEP I).bound : ℝ) = ((min I.2 I.1.numSets : ℕ) : ℝ) := rfl
    rw [hbd]
    exact le_trans (le_of_eq hinv) (by exact_mod_cast le_min hcard hcard_m)

/-- Equivalence between `setCoverLanguage` and membership of `setCoverToOnRouteBFEP I` in
`bfepOnRouteLanguage`. -/
theorem setCoverToOnRouteBFEP_mem_iff (I : SetCoverDecisionInstance) :
    setCoverToOnRouteBFEP I ∈ bfepOnRouteLanguage ↔ I ∈ setCoverLanguage := by
  simp only [mem_bfepOnRouteLanguage_iff, setCoverToOnRouteBFEP_regime, and_true]
  exact setCoverToOnRouteBFEP_mem_decision_iff I

/-- The on-route reduction `setCoverToOnRouteBFEP` is computable in polynomial time into the unary
encoding `encodeUnaryBFEPDecision`. -/
theorem computableInPolyTime_setCoverToOnRouteBFEP :
    ComputableInPolyTime encodeSetCoverDecision encodeUnaryBFEPDecision setCoverToOnRouteBFEP := by
  refine computableInPolyTime_toBFEPDecision ?_ ?_
  · have hn := poly_sc_numElems; have hm := poly_sc_numSets
    have hk := computableInPolyTime_snd encodeSetCover unaryUnit
    have hc0 := computableInPolyTime_const encodeSetCoverDecision unaryUnit (0 : ℕ)
    have hc1 := computableInPolyTime_const encodeSetCoverDecision unaryUnit (1 : ℕ)
    have he0 := computableInPolyTime_const encodeSetCoverDecision (id : List Bool → List Bool)
      (encodeUnaryNat 0)
    have he1 := computableInPolyTime_const encodeSetCoverDecision (id : List Bool → List Bool)
      (encodeUnaryNat 1)
    let enc {f} (hf : ComputableInPolyTime encodeSetCoverDecision unaryUnit f) :=
      hf.comp computableInPolyTime_encodeUnaryNat
    let rep {c v} (hc : ComputableInPolyTime encodeSetCoverDecision unaryUnit c)
        (hv : ComputableInPolyTime encodeSetCoverDecision unaryUnit v) :=
      computableInPolyTime_encodeUnaryNatList_replicate hc hv
    have hA := (he1 ++ₚ he1 ++ₚ (enc hn ++ₚ (he0 ++ₚ he0))) ++ₚ
      ((enc hm ++ₚ he0) ++ₚ (enc (poly_max hn hc1) ++ₚ enc (poly_min hk hm)))
    have hB := rep hn hc1 ++ₚ (rep (poly_add hm hn) hc0 ++ₚ rep hn hc1)
    have hC := (enc hm ++ₚ (he0 ++ₚ he0)) ++ₚ rep hm hc1
    have hD := rep hm hc1 ++ₚ
      rep (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add hn hn) hm) hn) hn)
        (poly_mul hn hm)) hn) hc0
    refine ((hA ++ₚ hB ++ₚ hC) ++ₚ hD).of_eq fun I ↦ ?_
    simp only [BFEPDecisionInstance.toNatList_def, BFEPDecisionInstance.flattenStrategicState_def,
      BFEPDecisionInstance.flattenStrategicIdxFn_def, setCoverToOnRouteBFEP,
      flatMap_finRange_one, flatMap_finRange_nil, flatMap_finRange_singleton, map_finRange_const,
      flatMap_finRange_replicate, List.finRange_zero, List.map_nil, List.flatMap_nil,
      List.nil_append, List.append_nil, List.replicate_one, ← List.replicate_add,
      encodeUnaryNatList_append, encodeUnaryNatList_cons, List.append_assoc, List.cons_append,
      Function.comp_apply, Nat.one_mul, Nat.add_assoc]
  · have hm' := (computableInPolyTime_fst encodeSetCoverDecision unaryUnit).comp poly_sc_numSets
    refine (poly_sc_numElems.build_flatMap_bool (hm'.build_bool_list poly_sc_mem)).of_eq fun I ↦ ?_
    rw [BFEPDecisionInstance.toBits_def]
    symm
    refine flatMap_finRange_eq_range _ _ fun r ↦ map_finRange_eq_range _ _ fun j ↦ ?_
    let r₀ : Fin I.1.numElems := ⟨r.1, r.2⟩
    let j₀ : Fin I.1.numSets := ⟨j.1, j.2⟩
    have hj : j.1 < I.1.numSets := j.2
    have hr : r.1 < I.1.numElems := r.2
    have hbit : (setCoverBits I.1).getD (j.1 * I.1.numElems + r.1) false =
        decide (r₀ ∈ I.1.sets j₀) := setCoverBits_getD_entry I.1 j₀ r₀
    simp only [hj, hr, decide_true, Bool.true_and, hbit]
    change decide (j₀ ∈ Finset.univ.filter (fun j' ↦ r₀ ∈ I.1.sets j')) =
      decide (r₀ ∈ I.1.sets j₀)
    congr 1
    simp [Finset.mem_filter]

/-- **Remark 3.1**: proves the strong NP-hardness reduction
referenced in Remark 3.1 (`main_revision_arxiv.tex:355-357`, `arXiv:2508.05863v3`) for the BFEP
with one investment period, one time interval, and only on-route BEBs. -/
theorem prop_np_hard_route :
    Computability.IsStronglyNPHard encodeUnaryBFEPDecision bfepOnRouteLanguage :=
  Computability.IsStronglyNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨setCoverToOnRouteBFEP, computableInPolyTime_setCoverToOnRouteBFEP,
          fun I ↦ (setCoverToOnRouteBFEP_mem_iff I).symm⟩))

/-! ### Strong NP-Hardness with Only Depot BEBs (Remark 3.1) -/

/-- Set-cover reduction constructing a single-period, depot-BEB-only BFEP decision instance with
`T = |R| + 1` time intervals, unit battery capacity `s_b = 1`, and unit charging time `\kappa = 1`.
-/
@[expose] def setCoverToDepotBFEP (I : SetCoverDecisionInstance) : BFEPDecisionInstance :=
  let H := I.1; let k := I.2; let n := H.numElems; let m := H.numSets
  { numPeriods := 1, numIntervals := n + 1, numRoutes := n, numBebTypes := 1, numDepots := m,
    numTerminals := 0, numChargerTypes := 1, fastSharing := 1, bound := min k m,
    batteryCap := fun _ ↦ 1, terminalsOf := fun _ ↦ ∅, chargeTime := fun _ _ _ _ _ ↦ 1,
    demand := fun _ _ t ↦ if t.1 = 0 then 1 else 0,
    initialState :=
      { depotCharger := fun _ _ ↦ 0, termCharger := Fin.elim0, depotBeb := fun _ _ ↦ 0,
        onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 1 },
    investBudget := fun _ ↦ m, bebTarget := fun _ ↦ 0, retireCap := fun _ ↦ 0,
    depotCap := fun _ ↦ 1, terminalCap := Fin.elim0,
    investCostWeight := fun _ idx ↦ match idx with | .inl (_, _) => 1 | _ => 0,
    maintCostWeight := fun _ _ ↦ 0, serviceCost := fun _ _ _ _ _ ↦ 0,
    idleCost := fun _ _ _ _ _ ↦ 0,
    chargeCost := fun _ r _ i _ _ _ ↦ if r ∈ H.sets i then 0 else m,
    onRouteCost := fun _ _ j _ ↦ j.elim0, convCost := fun _ _ _ ↦ 0 }

lemma setCoverToDepotBFEP_isWellFormed (I : SetCoverDecisionInstance) :
    (setCoverToDepotBFEP I).IsWellFormed :=
  BFEPDecisionInstance.isWellFormed_iff.mpr
    ⟨Nat.one_pos, Nat.succ_pos _, Nat.one_pos, fun _ ↦ Nat.one_pos, fun _ _ _ _ _ ↦ Nat.one_pos⟩

lemma setCoverToDepotBFEP_regime (I : SetCoverDecisionInstance) :
    (setCoverToDepotBFEP I).IsOnePeriod ∧ (setCoverToDepotBFEP I).IsOnlyDepotBEB := by
  simp [setCoverToDepotBFEP]

private lemma depot_periodInvestCost (I : SetCoverDecisionInstance)
    (x : StrategicPlan (Fin (setCoverToDepotBFEP I).numRoutes)
      (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
      (Fin (setCoverToDepotBFEP I).numTerminals)
      (Fin (setCoverToDepotBFEP I).numChargerTypes)
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).numPeriods) :
    ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).periodInvestCost x ⟨0, Nat.one_pos⟩ =
      ∑ i : Fin (setCoverToDepotBFEP I).numDepots,
        ((x ⟨0, Nat.one_pos⟩).depotCharger i ⟨0, Nat.one_pos⟩ : ℝ) := by
  let inst := (setCoverToDepotBFEP I).toBFEPInstance (setCoverToDepotBFEP_isWellFormed I)
  have hprev : inst.prevState x ⟨0, Nat.one_pos⟩ = inst.initialState :=
    inst.prevState_zero x Nat.one_pos
  rw [BFEPInstance.periodInvestCost_apply, hprev]
  change weightedSumLinearMap ((setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩)
    ((x ⟨0, Nat.one_pos⟩).toRealVec - (setCoverToDepotBFEP I).initialState.toRealVec) = _
  rw [weightedSumLinearMap_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsum_j : (∑ j : Fin (setCoverToDepotBFEP I).numTerminals,
      ((setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩ (.inr (.inl j)) : ℝ) *
        ((x ⟨0, Nat.one_pos⟩).toRealVec -
          (setCoverToDepotBFEP I).initialState.toRealVec) (.inr (.inl j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
  have hsum_rb : (∑ r : Fin (setCoverToDepotBFEP I).numRoutes,
      ∑ b : Fin (setCoverToDepotBFEP I).numBebTypes,
        ((setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
            (.inr (.inr (.inl (r, b)))) : ℝ) *
          ((x ⟨0, Nat.one_pos⟩).toRealVec -
            (setCoverToDepotBFEP I).initialState.toRealVec) (.inr (.inr (.inl (r, b))))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      have hw0 : (setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inl (r, b)))) = 0 := rfl
      rw [hw0, Nat.cast_zero, zero_mul]
  have hsum_or : (∑ r : Fin (setCoverToDepotBFEP I).numRoutes,
      ((setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inl r)))) : ℝ) *
        ((x ⟨0, Nat.one_pos⟩).toRealVec -
          (setCoverToDepotBFEP I).initialState.toRealVec) (.inr (.inr (.inr (.inl r))))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hw0 : (setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inl r)))) = 0 := rfl
      rw [hw0, Nat.cast_zero, zero_mul]
  have hsum_cv : (∑ r : Fin (setCoverToDepotBFEP I).numRoutes,
      ((setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inr r)))) : ℝ) *
        ((x ⟨0, Nat.one_pos⟩).toRealVec -
          (setCoverToDepotBFEP I).initialState.toRealVec) (.inr (.inr (.inr (.inr r))))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hw0 : (setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
          (.inr (.inr (.inr (.inr r)))) = 0 := rfl
      rw [hw0, Nat.cast_zero, zero_mul]
  rw [hsum_j, hsum_rb, hsum_or, hsum_cv, add_zero, add_zero, add_zero, add_zero]
  have huniq : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numChargerTypes)) =
      {⟨0, Nat.one_pos⟩} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp k.2)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [huniq, Finset.sum_singleton]
  have hw1 : (setCoverToDepotBFEP I).investCostWeight ⟨0, Nat.one_pos⟩
      (.inl (i, ⟨0, Nat.one_pos⟩)) = 1 := rfl
  have hinit : (setCoverToDepotBFEP I).initialState.depotCharger i ⟨0, Nat.one_pos⟩ = 0 := rfl
  simp [Pi.sub_apply, StrategicState.toRealVec_depotCharger, hw1, hinit]

private lemma depot_maintCost (I : SetCoverDecisionInstance)
    (xp : StrategicState (Fin (setCoverToDepotBFEP I).numRoutes)
      (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
      (Fin (setCoverToDepotBFEP I).numTerminals)
      (Fin (setCoverToDepotBFEP I).numChargerTypes)) :
    ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).maintCost ⟨0, Nat.one_pos⟩ xp.toRealVec = 0 := by
  change weightedSumLinearMap ((setCoverToDepotBFEP I).maintCostWeight ⟨0, Nat.one_pos⟩)
      xp.toRealVec = 0
  rw [weightedSumLinearMap_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    have h0 : (setCoverToDepotBFEP I).maintCostWeight ⟨0, Nat.one_pos⟩ idx = 0 := rfl
    rw [h0, Nat.cast_zero, zero_mul]

private lemma depot_operationalCost (I : SetCoverDecisionInstance)
    (y : OperationalVars (Fin (setCoverToDepotBFEP I).numRoutes)
      (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
      (Fin (setCoverToDepotBFEP I).numTerminals)
      (Fin (setCoverToDepotBFEP I).numChargerTypes)
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).batteryCap
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).numIntervals ℝ) :
    let : NeZero ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).numIntervals := ⟨Nat.succ_ne_zero _⟩
    ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).operationalCost ⟨0, Nat.one_pos⟩ y =
      ∑ r : Fin (setCoverToDepotBFEP I).numRoutes,
        ∑ i : Fin (setCoverToDepotBFEP I).numDepots,
        ∑ t : ZMod ((setCoverToDepotBFEP I).toBFEPInstance
          (setCoverToDepotBFEP_isWellFormed I)).numIntervals,
        (if (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈ I.1.sets ⟨i.1, i.2⟩ then (0 : ℝ) else
          (I.1.numSets : ℝ)) *
          y.z r ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t := by
  let inst := (setCoverToDepotBFEP I).toBFEPInstance (setCoverToDepotBFEP_isWellFormed I)
  have : NeZero inst.numIntervals := inst.neZero_numIntervals
  rw [BFEPInstance.operationalCost_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hs1 : ∑ b : Fin (setCoverToDepotBFEP I).numBebTypes, ∑ s : Fin (inst.batteryCap b),
      ∑ t : ZMod inst.numIntervals, inst.serviceCost ⟨0, Nat.one_pos⟩ r b s t * y.w r b s t = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by
      have hz : inst.serviceCost ⟨0, Nat.one_pos⟩ r b s t = 0 := Nat.cast_zero
      rw [hz, zero_mul]
  have hs2 : ∑ b : Fin (setCoverToDepotBFEP I).numBebTypes, ∑ s : Fin (inst.batteryCap b + 1),
      ∑ t : ZMod inst.numIntervals, inst.idleCost ⟨0, Nat.one_pos⟩ r b s t * y.v r b s t = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by
      have hz : inst.idleCost ⟨0, Nat.one_pos⟩ r b s t = 0 := Nat.cast_zero
      rw [hz, zero_mul]
  have hs4 : ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
      inst.onRouteCost ⟨0, Nat.one_pos⟩ r j t * y.wTilde r j t = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
  have hs5 : ∑ t : ZMod inst.numIntervals, inst.convCost ⟨0, Nat.one_pos⟩ r t * y.wHat r t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      have hz : inst.convCost ⟨0, Nat.one_pos⟩ r t = 0 := Nat.cast_zero
      rw [hz, zero_mul]
  change _ + _ + _ + _ + _ = _
  rw [hs1, hs2, hs4, hs5]
  simp only [zero_add, add_zero]
  have hub : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numBebTypes)) =
      {⟨0, Nat.one_pos⟩} := by
    ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp b.2)
  have huk : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numChargerTypes)) =
      {⟨0, Nat.one_pos⟩} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp k.2)
  have hus : (Finset.univ : Finset (Fin (inst.batteryCap ⟨0, Nat.one_pos⟩))) =
      {⟨0, Nat.one_pos⟩} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp s.2)
  rw [hub, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [huk, Finset.sum_singleton, hus, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcharge : inst.chargeCost ⟨0, Nat.one_pos⟩ r ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩
      ⟨0, Nat.one_pos⟩ t =
      if (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈ I.1.sets ⟨i.1, i.2⟩ then (0 : ℝ) else
        (I.1.numSets : ℝ) := by
    change ((if (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈ I.1.sets ⟨i.1, i.2⟩ then 0
      else I.1.numSets : ℕ) : ℝ) = _
    split_ifs <;> simp
  rw [hcharge]

private lemma depot_flow_sum_w_eq_sum_z (I : SetCoverDecisionInstance)
    (xp : StrategicState (Fin (setCoverToDepotBFEP I).numRoutes)
      (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
      (Fin (setCoverToDepotBFEP I).numTerminals)
      (Fin (setCoverToDepotBFEP I).numChargerTypes))
    (y : OperationalVars (Fin (setCoverToDepotBFEP I).numRoutes)
      (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
      (Fin (setCoverToDepotBFEP I).numTerminals)
      (Fin (setCoverToDepotBFEP I).numChargerTypes)
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).batteryCap
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).numIntervals ℕ)
    (hy : ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).IsOperationalFeasible ⟨0, Nat.one_pos⟩ xp y)
    (r : Fin (setCoverToDepotBFEP I).numRoutes) :
    let : NeZero ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).numIntervals := ⟨Nat.succ_ne_zero _⟩
    ∑ t : ZMod ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).numIntervals,
        (y.w r ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t : ℝ) =
      ∑ i : Fin (setCoverToDepotBFEP I).numDepots,
        ∑ t : ZMod ((setCoverToDepotBFEP I).toBFEPInstance
          (setCoverToDepotBFEP_isWellFormed I)).numIntervals,
          (y.z r ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t : ℝ) := by
  let inst := (setCoverToDepotBFEP I).toBFEPInstance (setCoverToDepotBFEP_isWellFormed I)
  have : NeZero inst.numIntervals := inst.neZero_numIntervals
  let b0 : Fin (setCoverToDepotBFEP I).numBebTypes := ⟨0, Nat.one_pos⟩
  let k0 : Fin (setCoverToDepotBFEP I).numChargerTypes := ⟨0, Nat.one_pos⟩
  let s0 : Fin (inst.batteryCap b0) := ⟨0, Nat.one_pos⟩
  let s1 : Fin (inst.batteryCap b0 + 1) := ⟨1, Nat.succ_lt_succ Nat.one_pos⟩
  have hyc := (inst.isOperationalConstraints_def ⟨0, Nat.one_pos⟩ xp y.toReal) ▸
    (inst.isOperationalFeasible_iff.mp hy)
  have hsum :
      ∑ t : ZMod inst.numIntervals, ((y.w r b0 s0 t : ℝ) + (y.v r b0 s1 t : ℝ)) =
      ∑ t : ZMod inst.numIntervals,
          ((∑ i : Fin (setCoverToDepotBFEP I).numDepots, (y.z r b0 i k0 s0 (t - 1) : ℝ)) +
            (y.v r b0 s1 (t - 1) : ℝ)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfl := hyc.2.2.2.1 r b0 t
    simp_rw [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z] at hfl
    have huk : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numChargerTypes)) = {k0} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp k.2)
    have hus : (Finset.univ : Finset (Fin (inst.batteryCap b0))) = {s0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp s.2)
    have hct : ∀ i k s', ((inst.chargeTime r b0 i k s' : ℕ) : ZMod inst.numIntervals) = 1 :=
      fun _ _ _ ↦ by change ((1 : ℕ) : ZMod _) = 1; norm_num
    change (y.w r b0 s0 t : ℝ) + (y.v r b0 s1 t : ℝ) =
      (∑ i, ∑ k, ∑ s', (y.z r b0 i k s' (t - (inst.chargeTime r b0 i k s' : ℕ)) : ℝ)) +
        (y.v r b0 s1 (t - 1) : ℝ) at hfl
    simp only [hct, huk, hus, Finset.sum_singleton] at hfl
    exact hfl
  have hv_shift :
      ∑ t : ZMod inst.numIntervals, (y.v r b0 s1 (t - 1) : ℝ) =
      ∑ t : ZMod inst.numIntervals, (y.v r b0 s1 t : ℝ) :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod inst.numIntervals)) (fun t ↦ (y.v r b0 s1 t : ℝ))
  have hz_shift : ∀ i : Fin (setCoverToDepotBFEP I).numDepots,
      ∑ t : ZMod inst.numIntervals, (y.z r b0 i k0 s0 (t - 1) : ℝ) =
        ∑ t : ZMod inst.numIntervals, (y.z r b0 i k0 s0 t : ℝ) := fun i ↦
    Equiv.sum_comp (Equiv.subRight (1 : ZMod inst.numIntervals))
      (fun t ↦ (y.z r b0 i k0 s0 t : ℝ))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hv_shift, Finset.sum_comm] at hsum
  simp_rw [hz_shift] at hsum
  change (∑ t : ZMod inst.numIntervals, (y.w r b0 s0 t : ℝ)) =
    ∑ i : Fin (setCoverToDepotBFEP I).numDepots, ∑ t : ZMod inst.numIntervals,
      (y.z r b0 i k0 s0 t : ℝ)
  linarith

private lemma depot_chargeCost_ge_term (I : SetCoverDecisionInstance)
    (y : OperationalVars (Fin (setCoverToDepotBFEP I).numRoutes)
      (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
      (Fin (setCoverToDepotBFEP I).numTerminals)
      (Fin (setCoverToDepotBFEP I).numChargerTypes)
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).batteryCap
      ((setCoverToDepotBFEP I).toBFEPInstance
        (setCoverToDepotBFEP_isWellFormed I)).numIntervals ℕ)
    (r : Fin (setCoverToDepotBFEP I).numRoutes) (i₀ : Fin (setCoverToDepotBFEP I).numDepots)
    (t₀ : ZMod ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).numIntervals)
    (hnotmem : (⟨r.1, r.2⟩ : Fin I.1.numElems) ∉ I.1.sets ⟨i₀.1, i₀.2⟩)
    (hzpos : 0 < y.z r ⟨0, Nat.one_pos⟩ i₀ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t₀) :
    (I.1.numSets : ℝ) ≤ ((setCoverToDepotBFEP I).toBFEPInstance
      (setCoverToDepotBFEP_isWellFormed I)).operationalCost ⟨0, Nat.one_pos⟩ y.toReal := by
  let inst := (setCoverToDepotBFEP I).toBFEPInstance (setCoverToDepotBFEP_isWellFormed I)
  have : NeZero inst.numIntervals := inst.neZero_numIntervals
  rw [depot_operationalCost]
  simp only [OperationalVars.toReal_z]
  have hnn : ∀ r' i t,
      0 ≤ (if (⟨r'.1, r'.2⟩ : Fin I.1.numElems) ∈ I.1.sets ⟨i.1, i.2⟩ then (0 : ℝ) else
        (I.1.numSets : ℝ)) *
        (y.z r' ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t : ℝ) :=
    fun _ _ _ ↦ mul_nonneg (by split_ifs <;> positivity) (Nat.cast_nonneg _)
  have h1 : (I.1.numSets : ℝ) ≤
      (if (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈ I.1.sets ⟨i₀.1, i₀.2⟩ then (0 : ℝ) else
        (I.1.numSets : ℝ)) *
        (y.z r ⟨0, Nat.one_pos⟩ i₀ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t₀ : ℝ) := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotmem]
    have hge : (1 : ℝ) ≤
        (y.z r ⟨0, Nat.one_pos⟩ i₀ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t₀ : ℝ) := by
      exact_mod_cast hzpos
    nlinarith [Nat.cast_nonneg (α := ℝ) I.1.numSets]
  exact le_trans h1
    (le_trans (Finset.single_le_sum (f := fun t ↦ (if (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈
        I.1.sets ⟨i₀.1, i₀.2⟩ then (0 : ℝ) else (I.1.numSets : ℝ)) *
        (y.z r ⟨0, Nat.one_pos⟩ i₀ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t : ℝ))
      (fun t _ ↦ hnn r i₀ t) (Finset.mem_univ t₀))
    (le_trans (Finset.single_le_sum (f := fun i ↦ ∑ t, (if (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈
        I.1.sets ⟨i.1, i.2⟩ then (0 : ℝ) else (I.1.numSets : ℝ)) *
        (y.z r ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t : ℝ))
      (fun i _ ↦ Finset.sum_nonneg fun t _ ↦ hnn r i t) (Finset.mem_univ i₀))
      (Finset.single_le_sum (f := fun r' ↦ ∑ i, ∑ t, (if (⟨r'.1, r'.2⟩ : Fin I.1.numElems) ∈
        I.1.sets ⟨i.1, i.2⟩ then (0 : ℝ) else (I.1.numSets : ℝ)) *
        (y.z r' ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t : ℝ))
      (fun r' _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ hnn r' i t)
      (Finset.mem_univ r))))

/-- Equivalence between `setCoverLanguage` and membership of `setCoverToDepotBFEP I` in
`bfepDecisionLanguage`. -/
theorem setCoverToDepotBFEP_mem_decision_iff (I : SetCoverDecisionInstance) :
    setCoverToDepotBFEP I ∈ bfepDecisionLanguage ↔ I ∈ setCoverLanguage := by
  have hwf : (setCoverToDepotBFEP I).IsWellFormed := setCoverToDepotBFEP_isWellFormed I
  let inst := (setCoverToDepotBFEP I).toBFEPInstance hwf
  have : NeZero inst.numIntervals := inst.neZero_numIntervals
  have hP : inst.numPeriods = 1 := rfl
  let p0 : Fin inst.numPeriods := ⟨0, Nat.one_pos⟩
  let b0 : Fin (setCoverToDepotBFEP I).numBebTypes := ⟨0, Nat.one_pos⟩
  let k0 : Fin (setCoverToDepotBFEP I).numChargerTypes := ⟨0, Nat.one_pos⟩
  let s0 : Fin (inst.batteryCap b0) := ⟨0, Nat.one_pos⟩
  constructor
  · intro hd
    obtain ⟨h', x, hx, hcost, hoper⟩ := mem_bfepDecisionLanguage_imp_exists_operationalFeasible hd
    cases Subsingleton.elim h' hwf
    obtain ⟨y₀, hy₀⟩ := hoper p0
    have hsum_nat : ∑ i : Fin (setCoverToDepotBFEP I).numDepots, (x p0).depotCharger i k0 ≤
        min I.2 I.1.numSets := by
      have hreal := singlePeriod_invest_le_of_totalCost_le inst rfl rfl
        (depot_maintCost I (x p0)) hcost
      have hinv := depot_periodInvestCost I x
      have hbd : ((setCoverToDepotBFEP I).bound : ℝ) = ((min I.2 I.1.numSets : ℕ) : ℝ) := rfl
      rw [hbd] at hreal
      exact_mod_cast (hinv ▸ hreal :
        ∑ i : Fin (setCoverToDepotBFEP I).numDepots, ((x p0).depotCharger i k0 : ℝ) ≤ _)
    let C : Finset (Fin I.1.numSets) := Finset.univ.filter fun i ↦
      0 < (x p0).depotCharger ⟨i.1, i.2⟩ k0
    refine mem_setCoverLanguage_iff.mpr ⟨C, ?_, ?_⟩
    · by_contra hnotcov
      rw [SetCoverInstance.isCover_iff] at hnotcov; push Not at hnotcov
      obtain ⟨r, hr_uncov⟩ := hnotcov
      let r' : Fin (setCoverToDepotBFEP I).numRoutes := ⟨r.1, r.2⟩
      have hcharge_lb : ∀ y, inst.IsOperationalFeasible p0 (x p0) y →
          (∃ i₀ : Fin (setCoverToDepotBFEP I).numDepots, 0 < (x p0).depotCharger i₀ k0) ∧
          (I.1.numSets : ℝ) ≤ inst.operationalCost p0 y.toReal := by
        intro y hy
        have hwHat0 : y.wHat r' 0 = 0 := wHat_eq_zero_of_retireCap_zero inst hx hy rfl r' 0
        have hyc := (inst.isOperationalConstraints_def p0 (x p0) y.toReal) ▸
          (inst.isOperationalFeasible_iff.mp hy)
        have hw0 : (1 : ℝ) ≤ (y.w r' b0 s0 0 : ℝ) := by
          have hd0 := hyc.2.2.1 r' 0
          have hdem1 : (inst.demand p0 r' 0 : ℝ) = 1 := by
            have h0val : (0 : ZMod inst.numIntervals).val = 0 := ZMod.val_zero
            change ((if (0 : ZMod inst.numIntervals).val = 0 then 1 else 0 : ℕ) : ℝ) = 1
            rw [h0val]; simp
          rw [hdem1, OperationalVars.toReal_wHat, hwHat0, Nat.cast_zero, add_zero] at hd0
          have hwt0 : (∑ j ∈ inst.terminalsOf r', y.toReal.wTilde r' j 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ j.elim0
          rw [hwt0, add_zero] at hd0
          simp_rw [OperationalVars.toReal_w] at hd0
          have hub : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numBebTypes)) = {b0} := by
            ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (Nat.lt_one_iff.mp b.2)
          have hus : (Finset.univ : Finset (Fin (inst.batteryCap b0))) = {s0} := by
            ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (Nat.lt_one_iff.mp s.2)
          rw [hub, Finset.sum_singleton, hus, Finset.sum_singleton] at hd0
          exact hd0
        have hzsum : (1 : ℝ) ≤ ∑ i : Fin (setCoverToDepotBFEP I).numDepots,
            ∑ t : ZMod inst.numIntervals, (y.z r' b0 i k0 s0 t : ℝ) := by
          rw [← depot_flow_sum_w_eq_sum_z I (x p0) y hy r']
          exact le_trans hw0
            (Finset.single_le_sum (f := fun t : ZMod inst.numIntervals ↦ (y.w r' b0 s0 t : ℝ))
              (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (0 : ZMod inst.numIntervals)))
        have hexz : ∃ i₀ : Fin (setCoverToDepotBFEP I).numDepots,
            ∃ t₀ : ZMod inst.numIntervals, 0 < y.z r' b0 i₀ k0 s0 t₀ := by
          by_contra hall; push Not at hall
          have hzero : ∑ i : Fin (setCoverToDepotBFEP I).numDepots,
              ∑ t : ZMod inst.numIntervals, (y.z r' b0 i k0 s0 t : ℝ) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun t _ ↦ by
              simp [Nat.eq_zero_of_le_zero (hall i t)]
          linarith
        obtain ⟨i₀, t₀, hzpos⟩ := hexz
        have hzle : (y.z r' b0 i₀ k0 s0 t₀ : ℝ) ≤ ((x p0).depotCharger i₀ k0 : ℝ) := by
          have hle1 : (y.z r' b0 i₀ k0 s0 t₀ : ℝ) ≤
              ∑ q : Fin (setCoverToDepotBFEP I).numRoutes, (y.z q b0 i₀ k0 s0 t₀ : ℝ) :=
            Finset.single_le_sum
              (f := fun q : Fin (setCoverToDepotBFEP I).numRoutes ↦ (y.z q b0 i₀ k0 s0 t₀ : ℝ))
              (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ r')
          have hdep := hyc.1 i₀ k0 t₀
          simp_rw [OperationalVars.toReal_z] at hdep
          have hub : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numBebTypes)) = {b0} := by
            ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (Nat.lt_one_iff.mp b.2)
          have hus : (Finset.univ : Finset (Fin (inst.batteryCap b0))) = {s0} := by
            ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (Nat.lt_one_iff.mp s.2)
          have hle2 : ∑ q : Fin (setCoverToDepotBFEP I).numRoutes, (y.z q b0 i₀ k0 s0 t₀ : ℝ) ≤
              ∑ b : Fin (setCoverToDepotBFEP I).numBebTypes,
              ∑ q : Fin (setCoverToDepotBFEP I).numRoutes,
              ∑ s : Fin (inst.batteryCap b),
              ∑ l ∈ Finset.range (inst.chargeTime q b i₀ k0 s),
                (y.z q b i₀ k0 s (t₀ - (l : ZMod inst.numIntervals)) : ℝ) := by
            rw [hub, Finset.sum_singleton]
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [hus, Finset.sum_singleton]
            have hq : inst.chargeTime q b0 i₀ k0 s0 = 1 := rfl
            rw [hq, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero]
          exact le_trans hle1 (le_trans hle2 hdep)
        have hi0_pos : 0 < (x p0).depotCharger i₀ k0 := by
          exact_mod_cast lt_of_lt_of_le (Nat.cast_pos.mpr hzpos) hzle
        have hnotmem : r ∉ I.1.sets ⟨i₀.1, i₀.2⟩ :=
          hr_uncov ⟨i₀.1, i₀.2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_pos⟩)
        exact ⟨⟨i₀, hi0_pos⟩, depot_chargeCost_ge_term I y r' i₀ t₀ hnotmem hzpos⟩
      obtain ⟨⟨i₀, hi0_pos⟩, _⟩ := hcharge_lb y₀ hy₀
      have hinv_ge1 : (1 : ℝ) ≤ inst.periodInvestCost x p0 := by
        have hinv := depot_periodInvestCost I x
        have h1 : (1 : ℝ) ≤ ((x p0).depotCharger i₀ k0 : ℝ) := by exact_mod_cast hi0_pos
        exact hinv.symm ▸ le_trans h1
          (Finset.single_le_sum
            (f := fun i : Fin (setCoverToDepotBFEP I).numDepots ↦
              ((x p0).depotCharger i k0 : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀))
      have hQ_ge_m : ((I.1.numSets : ℝ) : EReal) ≤ inst.operationalValue p0 (x p0) := by
        rw [BFEPInstance.operationalValue_def]
        refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hcharge_lb y hy).2
      have hmaint0 : inst.maintCost p0 (x p0).toRealVec = 0 := depot_maintCost I (x p0)
      have hbig :
          ((1 + (I.1.numSets : ℝ) : ℝ) : EReal) ≤ ((min I.2 I.1.numSets : ℕ) : EReal) := by
        calc ((1 + (I.1.numSets : ℝ) : ℝ) : EReal)
            = (1 : EReal) + (0 : EReal) + ((I.1.numSets : ℝ) : EReal) := by
              simp [EReal.coe_add]
          _ ≤ (inst.periodInvestCost x p0 : EReal) + (inst.maintCost p0 (x p0).toRealVec : EReal) +
                inst.operationalValue p0 (x p0) := by
              rw [hmaint0]
              exact add_le_add (add_le_add (EReal.coe_le_coe_iff.mpr hinv_ge1) le_rfl) hQ_ge_m
          _ = inst.bfepTotalCost x := (singlePeriod_bfepTotalCost_eq inst rfl rfl x).symm
          _ ≤ ((setCoverToDepotBFEP I).bound : EReal) := hcost
      rw [← EReal.coe_natCast, EReal.coe_le_coe_iff] at hbig
      have hbig_nat : 1 + I.1.numSets ≤ min I.2 I.1.numSets := by exact_mod_cast hbig
      omega
    · have hsum_eq : ∑ i : Fin I.1.numSets, (x p0).depotCharger ⟨i.1, i.2⟩ k0 =
          ∑ i : Fin (setCoverToDepotBFEP I).numDepots, (x p0).depotCharger i k0 := rfl
      calc C.card = ∑ _i ∈ C, 1 := by simp
        _ ≤ ∑ i ∈ C, (x p0).depotCharger ⟨i.1, i.2⟩ k0 :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin I.1.numSets, (x p0).depotCharger ⟨i.1, i.2⟩ k0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ i : Fin (setCoverToDepotBFEP I).numDepots, (x p0).depotCharger i k0 := hsum_eq
        _ ≤ min I.2 I.1.numSets := hsum_nat
        _ ≤ I.2 := min_le_left _ _
  · intro hSC
    obtain ⟨C, hC, hcard⟩ := mem_setCoverLanguage_iff.mp hSC
    have hcard_m : C.card ≤ I.1.numSets := by simpa using Finset.card_le_univ C
    let x : StrategicPlan (Fin (setCoverToDepotBFEP I).numRoutes)
        (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
        (Fin (setCoverToDepotBFEP I).numTerminals)
        (Fin (setCoverToDepotBFEP I).numChargerTypes) inst.numPeriods :=
      fun _ ↦
        { depotCharger := fun i _ ↦ if (⟨i.1, i.2⟩ : Fin I.1.numSets) ∈ C then 1 else 0,
          termCharger := Fin.elim0, depotBeb := fun _ _ ↦ 1,
          onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 0 }
    have hinv : inst.periodInvestCost x p0 = (C.card : ℝ) := by
      refine (depot_periodInvestCost I x).trans ?_
      have hs : ∑ i : Fin (setCoverToDepotBFEP I).numDepots,
          ((if (⟨i.1, i.2⟩ : Fin I.1.numSets) ∈ C then 1 else 0 : ℕ) : ℝ) =
          ∑ i : Fin I.1.numSets, (if i ∈ C then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hi : (⟨i.1, i.2⟩ : Fin I.1.numSets) = i := Fin.ext rfl
          rw [hi]; split_ifs <;> norm_num
      dsimp only [x]; rw [hs]; simp
    have hx : inst.IsStrategicFeasible x := (inst.isStrategicFeasible_iff).mpr fun p ↦ by
      have hp : p = p0 := Fin.ext (by have : p.1 < 1 := hP ▸ p.2; omega)
      subst hp
      refine ⟨le_trans (le_of_eq hinv) ?_,
        fun _ _ ↦ ?_, fun j ↦ j.elim0, fun _ ↦ ?_, ?_, ?_, Nat.zero_le _, ?_,
        fun i ↦ ?_, fun j ↦ j.elim0⟩
      · change (C.card : ℝ) ≤ ((setCoverToDepotBFEP I).investBudget p0 : ℝ)
        exact_mod_cast hcard_m
      · rw [inst.prevState_zero x Nat.one_pos]; exact Nat.zero_le _
      · rw [inst.prevState_zero x Nat.one_pos]
        exact Finset.sum_le_sum fun _ _ ↦ Nat.zero_le _
      · rw [inst.prevState_zero x Nat.one_pos]
        exact Finset.sum_le_sum fun _ _ ↦ Nat.zero_le _
      · rw [inst.prevState_zero x Nat.one_pos]
        exact Finset.sum_le_sum fun _ _ ↦ Nat.zero_le _
      · simp only [x, Finset.sum_const_zero]
        exact Nat.zero_le _
      · have huk : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numChargerTypes)) = {k0} := by
          ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (Nat.lt_one_iff.mp k.2)
        rw [huk, Finset.sum_singleton]
        change (if (⟨i.1, i.2⟩ : Fin I.1.numSets) ∈ C then 1 else 0) ≤ 1
        split_ifs <;> omega
    let pick : Fin I.1.numElems → Fin I.1.numSets := fun r ↦ Classical.choose (hC r)
    have hpick_mem : ∀ r, pick r ∈ C := fun r ↦ (Classical.choose_spec (hC r)).1
    have hpick_cov : ∀ r, r ∈ I.1.sets (pick r) := fun r ↦ (Classical.choose_spec (hC r)).2
    let y : OperationalVars (Fin (setCoverToDepotBFEP I).numRoutes)
        (Fin (setCoverToDepotBFEP I).numBebTypes) (Fin (setCoverToDepotBFEP I).numDepots)
        (Fin (setCoverToDepotBFEP I).numTerminals)
        (Fin (setCoverToDepotBFEP I).numChargerTypes) inst.batteryCap inst.numIntervals ℕ :=
      { w := fun _ _ _ t ↦ if t.val = 0 then 1 else 0,
        v := fun r _ s t ↦
          if s.1 = 0 then (if 1 ≤ t.val ∧ t.val ≤ r.1 then 1 else 0)
          else (if r.1 + 2 ≤ t.val then 1 else 0),
        z := fun r _ i _ _ t ↦
          if i.1 = (pick ⟨r.1, r.2⟩).1 ∧ t.val = r.1 + 1 then 1 else 0,
        wTilde := fun _ j _ ↦ j.elim0, wHat := fun _ _ ↦ 0 }
    have hT : inst.numIntervals = I.1.numElems + 1 := rfl
    have hR : (setCoverToDepotBFEP I).numRoutes = I.1.numElems := rfl
    have hsub1 : ∀ t : ZMod inst.numIntervals,
        (t - 1).val = if t.val = 0 then I.1.numElems else t.val - 1 := fun t ↦
      zmod_sub_one_val (n := I.1.numElems) t
    have hsumz : ∀ (r : Fin (setCoverToDepotBFEP I).numRoutes) (t : ZMod inst.numIntervals),
        ∑ i : Fin (setCoverToDepotBFEP I).numDepots, (y.z r b0 i k0 s0 t : ℝ) =
          if t.val = r.1 + 1 then (1 : ℝ) else 0 := fun r t ↦ by
      let i_r : Fin (setCoverToDepotBFEP I).numDepots :=
        ⟨(pick ⟨r.1, r.2⟩).1, (pick ⟨r.1, r.2⟩).2⟩
      rw [Finset.sum_eq_single i_r]
      · simp [y, i_r]
      · intro i _ hne
        have hne1 : i.1 ≠ (pick ⟨r.1, r.2⟩).1 := fun h ↦ hne (Fin.ext h)
        simp [y, hne1]
      · intro habs; exact absurd (Finset.mem_univ i_r) habs
    have hy : inst.IsOperationalFeasible p0 (x p0) y :=
      (inst.isOperationalFeasible_iff).mpr <|
      (inst.isOperationalConstraints_def p0 (x p0) y.toReal).mpr <| by
      have hub : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numBebTypes)) = {b0} := by
        ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (Nat.lt_one_iff.mp b.2)
      have huk : (Finset.univ : Finset (Fin (setCoverToDepotBFEP I).numChargerTypes)) = {k0} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (Nat.lt_one_iff.mp k.2)
      have hus : (Finset.univ : Finset (Fin (inst.batteryCap b0))) = {s0} := by
        ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (Nat.lt_one_iff.mp s.2)
      refine ⟨?_, fun j ↦ j.elim0, ?_, ?_, ?_, ?_, ?_,
        fun r _ ↦ ?_,
        fun _ _ ↦ by rw [OperationalVars.toReal_wHat],
        fun _ j _ _ ↦ Fin.elim0 j⟩
      · intro i k t
        have hk : k = k0 := Fin.ext (Nat.lt_one_iff.mp k.2)
        subst hk
        simp_rw [OperationalVars.toReal_z]
        rw [hub, Finset.sum_singleton]
        have hsub : ∀ q : Fin (setCoverToDepotBFEP I).numRoutes,
            (∑ s : Fin (inst.batteryCap b0), ∑ l ∈ Finset.range (inst.chargeTime q b0 i k0 s),
              (y.z q b0 i k0 s (t - (l : ZMod inst.numIntervals)) : ℝ)) =
            (y.z q b0 i k0 s0 t : ℝ) := fun q ↦ by
          rw [hus, Finset.sum_singleton]
          have hct : inst.chargeTime q b0 i k0 s0 = 1 := rfl
          rw [hct, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero]
        rw [Finset.sum_congr rfl fun q _ ↦ hsub q]
        by_cases ht0 : t.val = 0
        · rw [Finset.sum_eq_zero fun r _ ↦ by simp [y, ht0]]; exact Nat.cast_nonneg _
        · have hlt : t.val < I.1.numElems + 1 := hT ▸ ZMod.val_lt t
          have hlt' : t.val - 1 < (setCoverToDepotBFEP I).numRoutes := by
            change t.val - 1 < I.1.numElems; omega
          let r₀ : Fin (setCoverToDepotBFEP I).numRoutes := ⟨t.val - 1, hlt'⟩
          have hsingle : ∑ r : Fin (setCoverToDepotBFEP I).numRoutes,
              (y.z r b0 i k0 s0 t : ℝ) =
              if i.1 = (pick ⟨r₀.1, r₀.2⟩).1 then (1 : ℝ) else 0 := by
            rw [Finset.sum_eq_single r₀]
            · have htval : t.val = r₀.1 + 1 := by dsimp [r₀]; omega
              simp [y, htval]
            · intro r _ hne
              have : t.val ≠ r.1 + 1 := fun heq ↦ hne (Fin.ext (by dsimp [r₀]; omega))
              simp [y, this]
            · intro habs; exact absurd (Finset.mem_univ r₀) habs
          rw [hsingle]; dsimp [x]
          split_ifs with h1 h2
          · norm_num
          · exact absurd ((Fin.ext h1 : (⟨i.1, i.2⟩ : Fin I.1.numSets) = pick ⟨r₀.1, r₀.2⟩) ▸
              hpick_mem ⟨r₀.1, r₀.2⟩) h2
          · norm_num
          · norm_num
      · intro r t
        simp_rw [OperationalVars.toReal_w, OperationalVars.toReal_wHat]
        rw [hub, Finset.sum_singleton, hus, Finset.sum_singleton]
        have hwt0 : ∑ j ∈ inst.terminalsOf r, y.toReal.wTilde r j t = 0 :=
          Finset.sum_eq_zero fun j _ ↦ j.elim0
        have hdem : (inst.demand p0 r t : ℝ) = if t.val = 0 then (1 : ℝ) else 0 := by
          change ((if t.val = 0 then 1 else 0 : ℕ) : ℝ) = _
          split_ifs <;> norm_num
        rw [hwt0, add_zero, hdem]
        have hwval : (y.w r b0 s0 t : ℝ) = if t.val = 0 then 1 else 0 := by
          dsimp [y]; split_ifs <;> norm_num
        rw [hwval, show (y.wHat r t : ℝ) = 0 by simp [y], add_zero]
      · intro r b t
        have hb : b = b0 := Fin.ext (Nat.lt_one_iff.mp b.2)
        subst hb
        have _hlt : t.val < I.1.numElems + 1 := hT ▸ ZMod.val_lt t
        have hr2 : r.1 < I.1.numElems := r.2
        simp_rw [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
        have hct : ∀ i k s', ((inst.chargeTime r b0 i k s' : ℕ) : ZMod inst.numIntervals) = 1 :=
          fun _ _ _ ↦ by change ((1 : ℕ) : ZMod _) = 1; norm_num
        have hw_eq : y.w r b0 ⟨inst.batteryCap b0 - 1, Nat.sub_lt (inst.batteryCap_pos b0)
            Nat.one_pos⟩ t = y.w r b0 s0 t := rfl
        let s1 : Fin (inst.batteryCap b0 + 1) := ⟨1, Nat.succ_lt_succ Nat.one_pos⟩
        have hv_eq : y.v r b0 ⟨inst.batteryCap b0, Nat.lt_succ_self _⟩ t = y.v r b0 s1 t := rfl
        have hv_eq' : y.v r b0 ⟨inst.batteryCap b0, Nat.lt_succ_self _⟩ (t - 1) =
            y.v r b0 s1 (t - 1) := rfl
        change (y.w r b0 ⟨inst.batteryCap b0 - 1, _⟩ t : ℝ) +
            (y.v r b0 ⟨inst.batteryCap b0, _⟩ t : ℝ) =
          (∑ i, ∑ k, ∑ s', (y.z r b0 i k s' (t - _) : ℝ)) +
            (y.v r b0 ⟨inst.batteryCap b0, _⟩ (t - 1) : ℝ)
        simp only [hct, huk]
        have hs0_rew : ∀ i, (∑ s' : Fin (inst.batteryCap b0), (y.z r b0 i k0 s' (t - 1) : ℝ)) =
            (y.z r b0 i k0 s0 (t - 1) : ℝ) := fun i ↦ by rw [hus, Finset.sum_singleton]
        simp only [Finset.sum_singleton, hs0_rew]
        rw [hw_eq, hv_eq, hv_eq', hsumz r (t - 1)]
        dsimp [y, s0, s1]
        rw [hsub1 t]; split_ifs <;> norm_num <;> omega
      · intro _ b _ s hs1 hs2
        have hbcap : inst.batteryCap b = 1 := rfl
        omega
      · intro r b t
        have hb : b = b0 := Fin.ext (Nat.lt_one_iff.mp b.2)
        subst hb
        have _hlt : t.val < I.1.numElems + 1 := hT ▸ ZMod.val_lt t
        have hr2 : r.1 < I.1.numElems := r.2
        simp_rw [OperationalVars.toReal_z, OperationalVars.toReal_v, OperationalVars.toReal_w]
        let sv0 : Fin (inst.batteryCap b0 + 1) := ⟨0, Nat.succ_pos _⟩
        change (∑ i, ∑ k, (y.z r b0 i k ⟨0, _⟩ t : ℝ)) + (y.v r b0 sv0 t : ℝ) =
          (y.w r b0 ⟨0, _⟩ (t - 1) : ℝ) + (y.v r b0 sv0 (t - 1) : ℝ)
        simp only [huk, Finset.sum_singleton]
        have hz0 : (⟨0, inst.batteryCap_pos b0⟩ : Fin (inst.batteryCap b0)) = s0 := rfl
        rw [hz0, hsumz r t]
        dsimp [y, s0, sv0]
        rw [hsub1 t]; split_ifs <;> norm_num <;> omega
      · intro r b
        have hb : b = b0 := Fin.ext (Nat.lt_one_iff.mp b.2)
        subst hb
        simp_rw [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
        rw [hus, Finset.sum_singleton]
        let sv0 : Fin (inst.batteryCap b0 + 1) := ⟨0, Nat.succ_pos _⟩
        let sv1 : Fin (inst.batteryCap b0 + 1) := ⟨1, Nat.succ_lt_succ Nat.one_pos⟩
        have huv2 : (Finset.univ : Finset (Fin (inst.batteryCap b0 + 1))) = {sv0, sv1} := by
          ext s
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
            Fin.ext_iff]
          have hs : s.1 < 2 := s.2
          change s.1 = 0 ∨ s.1 = 1
          omega
        rw [huv2, Finset.sum_pair (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1))]
        have hzval0 : (0 : ZMod inst.numIntervals).val = 0 := ZMod.val_zero
        have hw0val : (y.w r b0 s0 0 : ℝ) = 1 := by dsimp only [y]; rw [hzval0]; norm_num
        have hv0val : (y.v r b0 sv0 0 : ℝ) = 0 := by dsimp only [y, sv0]; rw [hzval0]; norm_num
        have hv1val : (y.v r b0 sv1 0 : ℝ) = 0 := by dsimp only [y, sv1]; rw [hzval0]; norm_num
        have hzsum0 : (∑ i : Fin (setCoverToDepotBFEP I).numDepots,
            ∑ k : Fin (setCoverToDepotBFEP I).numChargerTypes,
            ∑ s ∈ ({s0} : Finset (Fin (inst.batteryCap b0))),
            ∑ l ∈ Finset.range (inst.chargeTime r b0 i k s),
              (y.z r b0 i k s (-(l : ZMod inst.numIntervals)) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
            rw [Finset.sum_singleton]
            have hct : inst.chargeTime r b0 i k s0 = 1 := rfl
            rw [hct, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero]
            dsimp only [y]; rw [hzval0]; norm_num
        rw [hw0val, hv0val, hv1val, hzsum0, add_zero, add_zero]
        have hx1 : ((x p0).depotBeb r b0 : ℝ) = 1 := by simp [x]
        rw [hx1]
        norm_num
      · simp_rw [OperationalVars.toReal_wTilde]
        rw [Finset.sum_eq_zero fun (j : Fin (setCoverToDepotBFEP I).numTerminals) _ ↦ Fin.elim0 j]
        simp [x]
    have hopcost0 : inst.operationalCost p0 y.toReal = 0 := by
      refine (depot_operationalCost I y.toReal).trans ?_
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun t _ ↦ ?_
      rw [OperationalVars.toReal_z]
      by_cases hi : i.1 = (pick ⟨r.1, r.2⟩).1
      · have hcov : (⟨r.1, r.2⟩ : Fin I.1.numElems) ∈ I.1.sets ⟨i.1, i.2⟩ := by
          have := hpick_cov ⟨r.1, r.2⟩
          rwa [show pick ⟨r.1, r.2⟩ = ⟨i.1, i.2⟩ from Fin.ext hi.symm] at this
        simp [hcov]
      · have hz : y.z r ⟨0, Nat.one_pos⟩ i ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ t = 0 := by
          simp [y, hi]
        rw [hz, Nat.cast_zero, mul_zero]
    rw [mem_bfepDecisionLanguage_iff]
    refine ⟨hwf, x, hx, singlePeriod_totalCost_le_of_operCost_zero inst rfl rfl
      (depot_maintCost I (x p0)) hy hopcost0 ?_⟩
    have hbd : ((setCoverToDepotBFEP I).bound : ℝ) = ((min I.2 I.1.numSets : ℕ) : ℝ) := rfl
    rw [hbd]
    exact le_trans (le_of_eq hinv) (by exact_mod_cast le_min hcard hcard_m)

/-- Equivalence between `setCoverLanguage` and membership of `setCoverToDepotBFEP I` in
`bfepDepotLanguage`. -/
theorem setCoverToDepotBFEP_mem_iff (I : SetCoverDecisionInstance) :
    setCoverToDepotBFEP I ∈ bfepDepotLanguage ↔ I ∈ setCoverLanguage := by
  simp only [mem_bfepDepotLanguage_iff, setCoverToDepotBFEP_regime, and_true]
  exact setCoverToDepotBFEP_mem_decision_iff I

/-- The depot reduction `setCoverToDepotBFEP` is computable in polynomial time into the unary
encoding `encodeUnaryBFEPDecision`. -/
theorem computableInPolyTime_setCoverToDepotBFEP :
    ComputableInPolyTime encodeSetCoverDecision encodeUnaryBFEPDecision setCoverToDepotBFEP := by
  refine computableInPolyTime_toBFEPDecision ?_ ?_
  · have hn := poly_sc_numElems; have hm := poly_sc_numSets
    have hk := computableInPolyTime_snd encodeSetCover unaryUnit
    have hc0 := computableInPolyTime_const encodeSetCoverDecision unaryUnit (0 : ℕ)
    have hc1 := computableInPolyTime_const encodeSetCoverDecision unaryUnit (1 : ℕ)
    have hn1 := poly_add hn hc1
    have he0 := computableInPolyTime_const encodeSetCoverDecision (id : List Bool → List Bool)
      (encodeUnaryNat 0)
    have he1 := computableInPolyTime_const encodeSetCoverDecision (id : List Bool → List Bool)
      (encodeUnaryNat 1)
    let enc {f} (hf : ComputableInPolyTime encodeSetCoverDecision unaryUnit f) :=
      hf.comp computableInPolyTime_encodeUnaryNat
    let rep {c v} (hc : ComputableInPolyTime encodeSetCoverDecision unaryUnit c)
        (hv : ComputableInPolyTime encodeSetCoverDecision unaryUnit v) :=
      computableInPolyTime_encodeUnaryNatList_replicate hc hv
    have hA := ((he1 ++ₚ enc hn1) ++ₚ (enc hn ++ₚ he1)) ++ₚ
      ((enc hm ++ₚ (he0 ++ₚ he1)) ++ₚ (he1 ++ₚ enc (poly_min hk hm)))
    have hB := he1 ++ₚ rep (poly_mul hn hm) hc1
    have hdem := hn.build_flatMap_bool
      (computableInPolyTime_const (encodeProdList encodeSetCoverDecision unaryUnit)
        (id : List Bool → List Bool) (encodeUnaryNat 1) ++ₚ
      computableInPolyTime_encodeUnaryNatList_replicate
        ((computableInPolyTime_fst encodeSetCoverDecision unaryUnit).comp hn)
        (computableInPolyTime_const _ unaryUnit (0 : ℕ)))
    have hC := rep (poly_add (poly_add hm hn) hn) hc0 ++ₚ
      (rep hn hc1 ++ₚ ((enc hm ++ₚ (he0 ++ₚ he0)) ++ₚ rep hm hc1))
    have hD := rep hm hc1 ++ₚ
      rep (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add hn hn)
        hn) hm) hn) hn) hn) (poly_mul hn hn1))
        (poly_mul hn (poly_mul (poly_add hc1 hc1) hn1))) hc0
    let enc1 := encodeProdList encodeSetCoverDecision unaryUnit
    let enc2 := encodeProdList enc1 unaryUnit
    have hcc_val := poly_sc_mem.ite (computableInPolyTime_const enc2 unaryUnit (0 : ℕ))
      (((computableInPolyTime_fst enc1 unaryUnit).comp
        (computableInPolyTime_fst encodeSetCoverDecision unaryUnit)).comp hm)
    have hcc_len := ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeSetCoverDecision unaryUnit)).comp hn1
    have hcc := hn.build_flatMap_bool
      (((computableInPolyTime_fst encodeSetCoverDecision unaryUnit).comp hm).build_flatMap_bool
        (computableInPolyTime_encodeUnaryNatList_replicate hcc_len hcc_val))
    have hF := rep (poly_mul hn hn1) hc0
    refine (((hA ++ₚ hB) ++ₚ (hdem ++ₚ hC)) ++ₚ (hD ++ₚ (hcc ++ₚ hF))).of_eq fun I ↦ ?_
    have hcc_eq : encodeUnaryNatList
        ((List.finRange I.1.numElems).flatMap fun r ↦
          (List.finRange I.1.numSets).flatMap fun i ↦
            List.replicate (I.1.numElems + 1) (if r ∈ I.1.sets i then 0 else I.1.numSets)) =
        (List.range I.1.numElems).flatMap fun r ↦
          (List.range I.1.numSets).flatMap fun i ↦
            encodeUnaryNatList (List.replicate (I.1.numElems + 1)
              (if decide (i < I.1.numSets) &&
                  (decide (r < I.1.numElems) &&
                    (setCoverBits I.1).getD (i * I.1.numElems + r) false)
               then 0 else I.1.numSets)) := by
      rw [encodeUnaryNatList_def, List.flatMap_assoc]
      refine flatMap_finRange_eq_range _ _ fun r ↦ ?_
      rw [List.flatMap_assoc]
      refine flatMap_finRange_eq_range _ _ fun i ↦ ?_
      rw [← encodeUnaryNatList_def]
      have hbit := setCoverBits_getD_entry I.1 i r
      simp only [i.2, r.2, decide_true, Bool.true_and, hbit, decide_eq_true_eq]
    have hdem_eq : encodeUnaryNatList
        ((List.finRange I.1.numElems).flatMap fun _ ↦ 1 :: List.replicate I.1.numElems 0) =
        (List.range I.1.numElems).flatMap fun _ ↦
          encodeUnaryNat 1 ++ encodeUnaryNatList (List.replicate I.1.numElems 0) := by
      rw [encodeUnaryNatList_def, List.flatMap_assoc]
      refine flatMap_finRange_eq_range _ _ fun _ ↦ ?_
      rw [← encodeUnaryNatList_def, encodeUnaryNatList_cons]
    simp only [BFEPDecisionInstance.toNatList_def, BFEPDecisionInstance.flattenStrategicState_def,
      BFEPDecisionInstance.flattenStrategicIdxFn_def, setCoverToDepotBFEP,
      flatMap_finRange_one, flatMap_finRange_nil, flatMap_finRange_singleton, map_finRange_const,
      flatMap_finRange_replicate, map_finRange_succ_zero_one, List.finRange_zero, List.map_nil,
      List.flatMap_nil, List.nil_append, List.append_nil, List.replicate_one,
      ← List.replicate_add, encodeUnaryNatList_append, encodeUnaryNatList_cons,
      List.append_assoc, List.cons_append, Function.comp_apply, Nat.one_mul, Nat.add_assoc,
      hdem_eq, hcc_eq]
  · refine (computableInPolyTime_const encodeSetCoverDecision (id : List Bool → List Bool)
      []).of_eq fun I ↦ ?_
    simp [BFEPDecisionInstance.toBits_def, setCoverToDepotBFEP]

/-- **Remark 3.1**: proves the strong NP-hardness reduction
referenced in Remark 3.1 (`main_revision_arxiv.tex:355-357`, `arXiv:2508.05863v3`) for the BFEP
with one investment period and only depot BEBs. -/
theorem prop_np_hard_depot :
    Computability.IsStronglyNPHard encodeUnaryBFEPDecision bfepDepotLanguage :=
  Computability.IsStronglyNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨setCoverToDepotBFEP, computableInPolyTime_setCoverToDepotBFEP,
          fun I ↦ (setCoverToDepotBFEP_mem_iff I).symm⟩))

/-- The unrestricted BFEP decision problem is strongly NP-hard. -/
theorem bfepDecisionLanguage_isStronglyNPHard :
    Computability.IsStronglyNPHard encodeUnaryBFEPDecision bfepDecisionLanguage :=
  Computability.IsStronglyNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨setCoverToOnRouteBFEP, computableInPolyTime_setCoverToOnRouteBFEP,
          fun I ↦ (setCoverToOnRouteBFEP_mem_decision_iff I).symm⟩))

end Papers.arxiv_2508_05863
