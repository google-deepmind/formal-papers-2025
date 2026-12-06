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

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_05863.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Integer-Encoded Decision Carrier and Languages for the BFEP

Defines the integer-encoded decision carrier `BFEPDecisionInstance` (including period BEB
acquisition targets `bebTarget`), its embedding `toBFEPInstance` into the general two-stage model
`BFEPInstance`, its row-major flattening maps (`toNatList`, `toBits`), the BFEP decision language
`bfepDecisionLanguage` together with the restricted on-route and depot sublanguages
(`bfepOnRouteLanguage`, `bfepDepotLanguage`), and linking lemmas to `BFEPInstance.bfepOptimalValue`
and operational feasibility.

## Main declarations

- `BFEPDecisionInstance`, `BFEPDecisionInstance.IsWellFormed`,
  `BFEPDecisionInstance.toBFEPInstance`.
- `BFEPDecisionInstance.flattenStrategicState`, `BFEPDecisionInstance.flattenStrategicIdxFn`,
  `BFEPDecisionInstance.toNatList`, `BFEPDecisionInstance.toBits`.
- `bfepDecisionLanguage`, `bfepOnRouteLanguage`, `bfepDepotLanguage`.
- `exists_operationalFeasible_of_bfepTotalCost_le_coe`,
  `mem_bfepDecisionLanguage_imp_optimalValue_le`,
  `mem_bfepDecisionLanguage_imp_exists_operationalFeasible`.

## Source correspondence

- `main_revision_arxiv.tex:248-284`: strategic parameters of the BFEP,
  including the period minimum BEB acquisition target `\eta_p^{\mathrm{LB}}` (`bebTarget`, eq.
  `(1f)` at `main_revision_arxiv.tex:270`).
- `main_revision_arxiv.tex:355-357` (Remark 3.1): decision
  formulation and strong NP-hardness of the BFEP in the restricted one-period on-route-BEB and
  depot-BEB regimes.
-/

public section

namespace Papers.arxiv_2508_05863

/-! ### Integer-Encoded BFEP Decision Carrier -/

/-- Natural-number-weighted linear functional `v ↦ ∑ idx, w idx * v idx`. -/
def weightedSumLinearMap {ι : Type*} [Fintype ι] (w : ι → ℕ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ idx : ι, (w idx : ℝ) * v idx
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

lemma weightedSumLinearMap_def {ι : Type*} [Fintype ι] (w : ι → ℕ) (v : ι → ℝ) :
    weightedSumLinearMap w v = ∑ idx : ι, (w idx : ℝ) * v idx := by rfl

@[simp] lemma weightedSumLinearMap_apply {ι : Type*} [Fintype ι] (w : ι → ℕ) (v : ι → ℝ) :
    weightedSumLinearMap w v = ∑ idx : ι, (w idx : ℝ) * v idx := by rfl

/-- Integer-encoded decision instance of the multi-period Bus Fleet Electrification Problem,
carrying finite index sizes, a target total-cost threshold `bound`, and all integer parameters
(including BEB acquisition targets `bebTarget` and retirement caps `retireCap`). -/
structure BFEPDecisionInstance where
  /-- Number of investment periods `P`. -/
  numPeriods : ℕ
  /-- Number of cyclic operational time intervals `T`. -/
  numIntervals : ℕ
  /-- Number of bus routes `|R|`. -/
  numRoutes : ℕ
  /-- Number of depot BEB types `|B|`. -/
  numBebTypes : ℕ
  /-- Number of candidate depot locations `|I|`. -/
  numDepots : ℕ
  /-- Number of candidate terminal locations `|J|`. -/
  numTerminals : ℕ
  /-- Number of depot charger types `|K|`. -/
  numChargerTypes : ℕ
  /-- Integer fast-charger sharing factor `\rho`. -/
  fastSharing : ℕ
  /-- Decision threshold on total BFEP cost. -/
  bound : ℕ
  /-- Battery capacity `s_b` of each depot BEB type `b`. -/
  batteryCap : Fin numBebTypes → ℕ
  /-- Terminal incidence sets `\mathcal{J}(r)` for each route `r`. -/
  terminalsOf : Fin numRoutes → Finset (Fin numTerminals)
  /-- Charging duration `\kappa_{rbiks}` from battery state `s < s_b`. -/
  chargeTime : Fin numRoutes → (b : Fin numBebTypes) → Fin numDepots →
    Fin numChargerTypes → Fin (batteryCap b) → ℕ
  /-- Service-level demand `d_r^{pt}`. -/
  demand : Fin numPeriods → Fin numRoutes → Fin numIntervals → ℕ
  /-- Initial strategic state `x_0`. -/
  initialState : StrategicState (Fin numRoutes) (Fin numBebTypes) (Fin numDepots)
    (Fin numTerminals) (Fin numChargerTypes)
  /-- Investment budget `I_p^{\mathrm{UB}}`. -/
  investBudget : Fin numPeriods → ℕ
  /-- Period minimum BEB acquisition target `\eta_p^{\mathrm{LB}}` (eq. (1f)). -/
  bebTarget : Fin numPeriods → ℕ
  /-- Conventional-bus retirement cap `\widehat{\eta}_p^{\mathrm{UB}}`. -/
  retireCap : Fin numPeriods → ℕ
  /-- Depot charger hosting capacity `\bar{\chi}_i^{\mathrm{UB}}`. -/
  depotCap : Fin numDepots → ℕ
  /-- Terminal fast-charger hosting capacity `\widetilde{\chi}_j^{\mathrm{UB}}`. -/
  terminalCap : Fin numTerminals → ℕ
  /-- Nonnegative integer weights defining linear investment costs `I_p`. -/
  investCostWeight : Fin numPeriods → StrategicIdx (Fin numRoutes) (Fin numBebTypes)
    (Fin numDepots) (Fin numTerminals) (Fin numChargerTypes) → ℕ
  /-- Nonnegative integer weights defining linear maintenance costs `H_p`. -/
  maintCostWeight : Fin numPeriods → StrategicIdx (Fin numRoutes) (Fin numBebTypes)
    (Fin numDepots) (Fin numTerminals) (Fin numChargerTypes) → ℕ
  /-- Integer depot BEB service costs `c^w_{ptrbs}`. -/
  serviceCost : Fin numPeriods → Fin numRoutes → (b : Fin numBebTypes) →
    Fin (batteryCap b) → Fin numIntervals → ℕ
  /-- Integer depot BEB idling costs `c^v_{ptrbs}`. -/
  idleCost : Fin numPeriods → Fin numRoutes → (b : Fin numBebTypes) →
    Fin (batteryCap b + 1) → Fin numIntervals → ℕ
  /-- Integer depot BEB charging costs `c^z_{ptrbiks}`. -/
  chargeCost : Fin numPeriods → Fin numRoutes → (b : Fin numBebTypes) →
    Fin numDepots → Fin numChargerTypes → Fin (batteryCap b) → Fin numIntervals → ℕ
  /-- Integer on-route BEB operating costs `c^{\widetilde{w}}_{ptrj}`. -/
  onRouteCost : Fin numPeriods → Fin numRoutes → Fin numTerminals → Fin numIntervals → ℕ
  /-- Integer conventional-bus operating costs `c^{\widehat{w}}_{ptr}`. -/
  convCost : Fin numPeriods → Fin numRoutes → Fin numIntervals → ℕ

namespace BFEPDecisionInstance

/-- Well-formedness predicate ensuring positivity of periods, intervals, fast-charging sharing,
battery capacities, and charging durations. -/
def IsWellFormed (d : BFEPDecisionInstance) : Prop :=
  0 < d.numPeriods ∧ 0 < d.numIntervals ∧ 0 < d.fastSharing ∧
  (∀ b, 0 < d.batteryCap b) ∧ (∀ r b i k s, 0 < d.chargeTime r b i k s)

lemma isWellFormed_def (d : BFEPDecisionInstance) :
    d.IsWellFormed =
      (0 < d.numPeriods ∧ 0 < d.numIntervals ∧ 0 < d.fastSharing ∧
       (∀ b, 0 < d.batteryCap b) ∧ (∀ r b i k s, 0 < d.chargeTime r b i k s)) := by rfl

@[simp] lemma isWellFormed_iff {d : BFEPDecisionInstance} :
    d.IsWellFormed ↔
      0 < d.numPeriods ∧ 0 < d.numIntervals ∧ 0 < d.fastSharing ∧
      (∀ b, 0 < d.batteryCap b) ∧ (∀ r b i k s, 0 < d.chargeTime r b i k s) := Iff.rfl

/-- Realizes a well-formed `BFEPDecisionInstance` as a full `BFEPInstance` with unit discount
factor `\gamma = 1` and natural-number-cast costs and budgets. -/
@[expose] def toBFEPInstance (d : BFEPDecisionInstance) (h : d.IsWellFormed) :
    BFEPInstance (Fin d.numRoutes) (Fin d.numBebTypes) (Fin d.numDepots)
      (Fin d.numTerminals) (Fin d.numChargerTypes) :=
  let h' := isWellFormed_iff.mp h
  let _ : NeZero d.numIntervals := ⟨h'.2.1.ne'⟩
  { numPeriods := d.numPeriods
    numIntervals := d.numIntervals
    numIntervals_pos := h'.2.1
    batteryCap := d.batteryCap
    batteryCap_pos := h'.2.2.2.1
    terminalsOf := d.terminalsOf
    fastSharing := (d.fastSharing : ℝ)
    fastSharing_pos := Nat.cast_pos.mpr h'.2.2.1
    chargeTime := d.chargeTime
    chargeTime_pos := h'.2.2.2.2
    demand := fun p r t ↦ d.demand p r ⟨t.val, ZMod.val_lt t⟩
    discountFactor := 1
    discountFactor_pos := by norm_num
    discountFactor_le_one := le_rfl
    initialState := d.initialState
    investBudget := fun p ↦ (d.investBudget p : ℝ)
    bebTarget := d.bebTarget
    retireCap := d.retireCap
    depotCap := d.depotCap
    terminalCap := d.terminalCap
    investCost := fun p ↦ weightedSumLinearMap (d.investCostWeight p)
    maintCost := fun p ↦ weightedSumLinearMap (d.maintCostWeight p)
    maintCost_mono := fun p u v huv ↦ by
      rw [weightedSumLinearMap_apply, weightedSumLinearMap_apply]
      exact Finset.sum_le_sum fun idx _ ↦
        mul_le_mul_of_nonneg_left (huv idx) (Nat.cast_nonneg _)
    serviceCost := fun p r b s t ↦ (d.serviceCost p r b s ⟨t.val, ZMod.val_lt t⟩ : ℝ)
    serviceCost_nonneg := fun _ _ _ _ _ ↦ Nat.cast_nonneg _
    idleCost := fun p r b s t ↦ (d.idleCost p r b s ⟨t.val, ZMod.val_lt t⟩ : ℝ)
    idleCost_nonneg := fun _ _ _ _ _ ↦ Nat.cast_nonneg _
    chargeCost := fun p r b i k s t ↦ (d.chargeCost p r b i k s ⟨t.val, ZMod.val_lt t⟩ : ℝ)
    chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ Nat.cast_nonneg _
    onRouteCost := fun p r j t ↦ (d.onRouteCost p r j ⟨t.val, ZMod.val_lt t⟩ : ℝ)
    onRouteCost_nonneg := fun _ _ _ _ ↦ Nat.cast_nonneg _
    convCost := fun p r t ↦ (d.convCost p r ⟨t.val, ZMod.val_lt t⟩ : ℝ)
    convCost_nonneg := fun _ _ _ ↦ Nat.cast_nonneg _ }

/-! ### Unary Encoding and Injectivity -/

/-- Row-major flattening of a `StrategicState` over `Fin`-indexed sets into `List ℕ`. -/
def flattenStrategicState {R B I J K : ℕ}
    (x : StrategicState (Fin R) (Fin B) (Fin I) (Fin J) (Fin K)) : List ℕ :=
  ((List.finRange I).flatMap fun i ↦ (List.finRange K).map fun k ↦ x.depotCharger i k) ++
  ((List.finRange J).map fun j ↦ x.termCharger j) ++
  ((List.finRange R).flatMap fun r ↦ (List.finRange B).map fun b ↦ x.depotBeb r b) ++
  ((List.finRange R).map fun r ↦ x.onRouteBeb r) ++
  ((List.finRange R).map fun r ↦ x.convBus r)

lemma flattenStrategicState_def {R B I J K : ℕ}
    (x : StrategicState (Fin R) (Fin B) (Fin I) (Fin J) (Fin K)) :
    flattenStrategicState x =
      ((List.finRange I).flatMap fun i ↦ (List.finRange K).map fun k ↦ x.depotCharger i k) ++
      ((List.finRange J).map fun j ↦ x.termCharger j) ++
      ((List.finRange R).flatMap fun r ↦ (List.finRange B).map fun b ↦ x.depotBeb r b) ++
      ((List.finRange R).map fun r ↦ x.onRouteBeb r) ++
      ((List.finRange R).map fun r ↦ x.convBus r) := by rfl

/-- Row-major flattening of a `StrategicIdx`-indexed weight function into `List ℕ`. -/
def flattenStrategicIdxFn {R B I J K : ℕ}
    (f : StrategicIdx (Fin R) (Fin B) (Fin I) (Fin J) (Fin K) → ℕ) : List ℕ :=
  ((List.finRange I).flatMap fun i ↦ (List.finRange K).map fun k ↦ f (.inl (i, k))) ++
  ((List.finRange J).map fun j ↦ f (.inr (.inl j))) ++
  ((List.finRange R).flatMap fun r ↦
    (List.finRange B).map fun b ↦ f (.inr (.inr (.inl (r, b))))) ++
  ((List.finRange R).map fun r ↦ f (.inr (.inr (.inr (.inl r))))) ++
  ((List.finRange R).map fun r ↦ f (.inr (.inr (.inr (.inr r)))))

lemma flattenStrategicIdxFn_def {R B I J K : ℕ}
    (f : StrategicIdx (Fin R) (Fin B) (Fin I) (Fin J) (Fin K) → ℕ) :
    flattenStrategicIdxFn f =
      ((List.finRange I).flatMap fun i ↦ (List.finRange K).map fun k ↦ f (.inl (i, k))) ++
      ((List.finRange J).map fun j ↦ f (.inr (.inl j))) ++
      ((List.finRange R).flatMap fun r ↦
        (List.finRange B).map fun b ↦ f (.inr (.inr (.inl (r, b))))) ++
      ((List.finRange R).map fun r ↦ f (.inr (.inr (.inr (.inl r))))) ++
      ((List.finRange R).map fun r ↦ f (.inr (.inr (.inr (.inr r))))) := by rfl

/-- Canonical fixed-order flattening of all natural-number fields of `BFEPDecisionInstance`. -/
def toNatList (d : BFEPDecisionInstance) : List ℕ :=
  [d.numPeriods, d.numIntervals, d.numRoutes, d.numBebTypes, d.numDepots, d.numTerminals,
    d.numChargerTypes, d.fastSharing, d.bound] ++
  ((List.finRange d.numBebTypes).map d.batteryCap) ++
  ((List.finRange d.numRoutes).flatMap fun r ↦ (List.finRange d.numBebTypes).flatMap fun b ↦
    (List.finRange d.numDepots).flatMap fun i ↦ (List.finRange d.numChargerTypes).flatMap fun k ↦
      (List.finRange (d.batteryCap b)).map (d.chargeTime r b i k)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numIntervals).map (d.demand p r)) ++
  flattenStrategicState d.initialState ++
  ((List.finRange d.numPeriods).map d.investBudget) ++
  ((List.finRange d.numPeriods).map d.bebTarget) ++
  ((List.finRange d.numPeriods).map d.retireCap) ++
  ((List.finRange d.numDepots).map d.depotCap) ++
  ((List.finRange d.numTerminals).map d.terminalCap) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ flattenStrategicIdxFn (d.investCostWeight p)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ flattenStrategicIdxFn (d.maintCostWeight p)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numBebTypes).flatMap fun b ↦
      (List.finRange (d.batteryCap b)).flatMap fun s ↦
        (List.finRange d.numIntervals).map (d.serviceCost p r b s)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numBebTypes).flatMap fun b ↦
      (List.finRange (d.batteryCap b + 1)).flatMap fun s ↦
        (List.finRange d.numIntervals).map (d.idleCost p r b s)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numBebTypes).flatMap fun b ↦ (List.finRange d.numDepots).flatMap fun i ↦
      (List.finRange d.numChargerTypes).flatMap fun k ↦
        (List.finRange (d.batteryCap b)).flatMap fun s ↦
          (List.finRange d.numIntervals).map (d.chargeCost p r b i k s)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numTerminals).flatMap fun j ↦
      (List.finRange d.numIntervals).map (d.onRouteCost p r j)) ++
  ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numIntervals).map (d.convCost p r))

lemma toNatList_def (d : BFEPDecisionInstance) :
    d.toNatList =
      [d.numPeriods, d.numIntervals, d.numRoutes, d.numBebTypes, d.numDepots, d.numTerminals,
        d.numChargerTypes, d.fastSharing, d.bound] ++
      ((List.finRange d.numBebTypes).map d.batteryCap) ++
      ((List.finRange d.numRoutes).flatMap fun r ↦ (List.finRange d.numBebTypes).flatMap fun b ↦
        (List.finRange d.numDepots).flatMap fun i ↦
          (List.finRange d.numChargerTypes).flatMap fun k ↦
            (List.finRange (d.batteryCap b)).map (d.chargeTime r b i k)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numIntervals).map (d.demand p r)) ++
      flattenStrategicState d.initialState ++
      ((List.finRange d.numPeriods).map d.investBudget) ++
      ((List.finRange d.numPeriods).map d.bebTarget) ++
      ((List.finRange d.numPeriods).map d.retireCap) ++
      ((List.finRange d.numDepots).map d.depotCap) ++
      ((List.finRange d.numTerminals).map d.terminalCap) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦
        flattenStrategicIdxFn (d.investCostWeight p)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦
        flattenStrategicIdxFn (d.maintCostWeight p)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numBebTypes).flatMap fun b ↦
          (List.finRange (d.batteryCap b)).flatMap fun s ↦
            (List.finRange d.numIntervals).map (d.serviceCost p r b s)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numBebTypes).flatMap fun b ↦
          (List.finRange (d.batteryCap b + 1)).flatMap fun s ↦
            (List.finRange d.numIntervals).map (d.idleCost p r b s)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numBebTypes).flatMap fun b ↦ (List.finRange d.numDepots).flatMap fun i ↦
          (List.finRange d.numChargerTypes).flatMap fun k ↦
            (List.finRange (d.batteryCap b)).flatMap fun s ↦
              (List.finRange d.numIntervals).map (d.chargeCost p r b i k s)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numTerminals).flatMap fun j ↦
          (List.finRange d.numIntervals).map (d.onRouteCost p r j)) ++
      ((List.finRange d.numPeriods).flatMap fun p ↦ (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numIntervals).map (d.convCost p r)) := by rfl

/-- Row-major Boolean incidence table for `terminalsOf`. -/
def toBits (d : BFEPDecisionInstance) : List Bool :=
  (List.finRange d.numRoutes).flatMap fun r ↦
    (List.finRange d.numTerminals).map fun j ↦ decide (j ∈ d.terminalsOf r)

lemma toBits_def (d : BFEPDecisionInstance) :
    d.toBits =
      (List.finRange d.numRoutes).flatMap fun r ↦
        (List.finRange d.numTerminals).map fun j ↦ decide (j ∈ d.terminalsOf r) := by rfl

end BFEPDecisionInstance

/-! ### Decision Languages and Operational-Feasibility Linking Lemmas -/

/-- General BFEP decision language: well-formed instances admitting a strategically feasible plan
whose total objective cost does not exceed `d.bound`. -/
def bfepDecisionLanguage : Set BFEPDecisionInstance :=
  {d | ∃ h : d.IsWellFormed, ∃ x,
    (d.toBFEPInstance h).IsStrategicFeasible x ∧
    (d.toBFEPInstance h).bfepTotalCost x ≤ (d.bound : EReal)}

lemma bfepDecisionLanguage_def :
    bfepDecisionLanguage =
      {d | ∃ h : d.IsWellFormed, ∃ x,
        (d.toBFEPInstance h).IsStrategicFeasible x ∧
        (d.toBFEPInstance h).bfepTotalCost x ≤ (d.bound : EReal)} := by rfl

@[simp] lemma mem_bfepDecisionLanguage_iff {d : BFEPDecisionInstance} :
    d ∈ bfepDecisionLanguage ↔
      ∃ h : d.IsWellFormed, ∃ x,
        (d.toBFEPInstance h).IsStrategicFeasible x ∧
        (d.toBFEPInstance h).bfepTotalCost x ≤ (d.bound : EReal) := Iff.rfl

/-- Predicate selecting single-period BFEP instances (`P = 1`). -/
def BFEPDecisionInstance.IsOnePeriod (d : BFEPDecisionInstance) : Prop :=
  d.numPeriods = 1

lemma BFEPDecisionInstance.isOnePeriod_def (d : BFEPDecisionInstance) :
    d.IsOnePeriod = (d.numPeriods = 1) := by rfl

@[simp] lemma BFEPDecisionInstance.isOnePeriod_iff {d : BFEPDecisionInstance} :
    d.IsOnePeriod ↔ d.numPeriods = 1 := Iff.rfl

/-- Predicate selecting single-interval BFEP instances (`T = 1`). -/
def BFEPDecisionInstance.IsOneInterval (d : BFEPDecisionInstance) : Prop :=
  d.numIntervals = 1

lemma BFEPDecisionInstance.isOneInterval_def (d : BFEPDecisionInstance) :
    d.IsOneInterval = (d.numIntervals = 1) := by rfl

@[simp] lemma BFEPDecisionInstance.isOneInterval_iff {d : BFEPDecisionInstance} :
    d.IsOneInterval ↔ d.numIntervals = 1 := Iff.rfl

/-- Predicate selecting on-route-BEB-only BFEP instances
(`B = I = K = ∅`, `\widehat{\eta}^{UB} = 0`). -/
def BFEPDecisionInstance.IsOnlyOnRouteBEB (d : BFEPDecisionInstance) : Prop :=
  d.numBebTypes = 0 ∧ d.numDepots = 0 ∧ d.numChargerTypes = 0 ∧ (∀ p, d.retireCap p = 0)

lemma BFEPDecisionInstance.isOnlyOnRouteBEB_def (d : BFEPDecisionInstance) :
    d.IsOnlyOnRouteBEB =
      (d.numBebTypes = 0 ∧ d.numDepots = 0 ∧ d.numChargerTypes = 0 ∧
        (∀ p, d.retireCap p = 0)) := by rfl

@[simp] lemma BFEPDecisionInstance.isOnlyOnRouteBEB_iff {d : BFEPDecisionInstance} :
    d.IsOnlyOnRouteBEB ↔
      d.numBebTypes = 0 ∧ d.numDepots = 0 ∧ d.numChargerTypes = 0 ∧
      (∀ p, d.retireCap p = 0) := Iff.rfl

/-- Predicate selecting depot-BEB-only BFEP instances (`J = ∅`, `\widehat{\eta}^{UB} = 0`). -/
def BFEPDecisionInstance.IsOnlyDepotBEB (d : BFEPDecisionInstance) : Prop :=
  d.numTerminals = 0 ∧ (∀ p, d.retireCap p = 0)

lemma BFEPDecisionInstance.isOnlyDepotBEB_def (d : BFEPDecisionInstance) :
    d.IsOnlyDepotBEB = (d.numTerminals = 0 ∧ (∀ p, d.retireCap p = 0)) := by rfl

@[simp] lemma BFEPDecisionInstance.isOnlyDepotBEB_iff {d : BFEPDecisionInstance} :
    d.IsOnlyDepotBEB ↔ d.numTerminals = 0 ∧ (∀ p, d.retireCap p = 0) := Iff.rfl

/-- Decision language for the BFEP with one period, one time interval, and only on-route BEBs. -/
def bfepOnRouteLanguage : Set BFEPDecisionInstance :=
  {d | d ∈ bfepDecisionLanguage ∧ d.IsOnePeriod ∧ d.IsOneInterval ∧ d.IsOnlyOnRouteBEB}

lemma bfepOnRouteLanguage_def :
    bfepOnRouteLanguage =
      {d | d ∈ bfepDecisionLanguage ∧ d.IsOnePeriod ∧ d.IsOneInterval ∧ d.IsOnlyOnRouteBEB} :=
  by rfl

@[simp] lemma mem_bfepOnRouteLanguage_iff {d : BFEPDecisionInstance} :
    d ∈ bfepOnRouteLanguage ↔
      d ∈ bfepDecisionLanguage ∧ d.IsOnePeriod ∧ d.IsOneInterval ∧ d.IsOnlyOnRouteBEB := Iff.rfl

/-- Decision language for the BFEP with one period and only depot BEBs (Remark 3.1; nontrivial
instances with `|R| ≥ 1` in the set-cover reduction satisfy `T = |R| + 1 ≥ 2`). -/
def bfepDepotLanguage : Set BFEPDecisionInstance :=
  {d | d ∈ bfepDecisionLanguage ∧ d.IsOnePeriod ∧ d.IsOnlyDepotBEB}

lemma bfepDepotLanguage_def :
    bfepDepotLanguage =
      {d | d ∈ bfepDecisionLanguage ∧ d.IsOnePeriod ∧ d.IsOnlyDepotBEB} := by rfl

@[simp] lemma mem_bfepDepotLanguage_iff {d : BFEPDecisionInstance} :
    d ∈ bfepDepotLanguage ↔
      d ∈ bfepDecisionLanguage ∧ d.IsOnePeriod ∧ d.IsOnlyDepotBEB := Iff.rfl

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ a ∈ s, f a ≠ ⊥) : ∑ a ∈ s, f a ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)⟩

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hnb : ∀ a ∈ s, f a ≠ ⊥) {a₀ : ι} (ha₀ : a₀ ∈ s) (htop : f a₀ = ⊤) :
    ∑ a ∈ s, f a = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f ha₀, htop]
  exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot (s.erase a₀) f
    fun b hb ↦ hnb b (Finset.mem_of_mem_erase hb))

/-- Any strategic plan with finite total cost (bounded above by a real number) admits a feasible
integer operational schedule in every planning period. -/
theorem exists_operationalFeasible_of_bfepTotalCost_le_coe
    {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (inst : BFEPInstance R B I J K)
    {x : StrategicPlan R B I J K inst.numPeriods} {bound : ℝ}
    (hcost : inst.bfepTotalCost x ≤ (bound : EReal)) :
    ∀ p : Fin inst.numPeriods, ∃ y, inst.IsOperationalFeasible p (x p) y := by
  intro p₀
  by_contra hinf
  have hQtop : inst.operationalValue p₀ (x p₀) = ⊤ :=
    inst.operationalValue_eq_top_of_infeasible p₀ (x p₀) hinf
  have hdisc_pos : ∀ p : Fin inst.numPeriods,
      (0 : EReal) < ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) :=
    fun p ↦ EReal.coe_pos.mpr (pow_pos inst.discountFactor_pos (p.1 + 1))
  have hterm_ne_bot : ∀ p : Fin inst.numPeriods,
      ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
        ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p)) ≠ ⊥ := by
    intro p
    have hQnb : inst.operationalValue p (x p) ≠ ⊥ := by
      intro hbot
      have h0 := inst.operationalValue_nonneg p (x p)
      rw [hbot] at h0
      exact not_lt_of_ge h0 (EReal.bot_lt_coe 0)
    have hOnb : inst.periodOperCost p (x p) ≠ ⊥ := by
      rw [BFEPInstance.periodOperCost_def]
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hQnb⟩
    have hsum_nb : (inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hOnb⟩
    generalize hz : (inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p) = z at *
    induction z using EReal.rec with
    | bot => exact absurd rfl hsum_nb
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.mul_top_of_pos (hdisc_pos p)]; exact top_ne_bot
  have hterm_top : ((inst.discountFactor ^ (p₀.1 + 1) : ℝ) : EReal) *
      ((inst.periodInvestCost x p₀ : EReal) + inst.periodOperCost p₀ (x p₀)) = ⊤ := by
    rw [BFEPInstance.periodOperCost_def, hQtop,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact EReal.mul_top_of_pos (hdisc_pos p₀)
  have htot : inst.bfepTotalCost x = ⊤ := by
    rw [BFEPInstance.bfepTotalCost_def]
    exact finset_sum_ereal_eq_top_of_mem Finset.univ _ (fun p _ ↦ hterm_ne_bot p)
      (Finset.mem_univ p₀) hterm_top
  rw [htot] at hcost
  exact EReal.coe_ne_top bound (top_le_iff.mp hcost)

/-- Membership in `bfepDecisionLanguage` implies `bfepOptimalValue ≤ d.bound`. -/
theorem mem_bfepDecisionLanguage_imp_optimalValue_le {d : BFEPDecisionInstance}
    (hd : d ∈ bfepDecisionLanguage) :
    ∃ h : d.IsWellFormed, (d.toBFEPInstance h).bfepOptimalValue ≤ (d.bound : EReal) := by
  rcases hd with ⟨h, x, hx, hcost⟩
  refine ⟨h, le_trans ?_ hcost⟩
  rw [BFEPInstance.bfepOptimalValue_def]
  exact sInf_le ⟨x, hx, rfl⟩

/-- Membership in `bfepDecisionLanguage` yields a strategically feasible plan with total cost at
most `d.bound` and a feasible integer operational schedule in every period. -/
theorem mem_bfepDecisionLanguage_imp_exists_operationalFeasible {d : BFEPDecisionInstance}
    (hd : d ∈ bfepDecisionLanguage) :
    ∃ h : d.IsWellFormed, ∃ x,
      (d.toBFEPInstance h).IsStrategicFeasible x ∧
      (d.toBFEPInstance h).bfepTotalCost x ≤ (d.bound : EReal) ∧
      ∀ p : Fin d.numPeriods, ∃ y, (d.toBFEPInstance h).IsOperationalFeasible p (x p) y := by
  rcases hd with ⟨h, x, hx, hcost⟩
  refine ⟨h, x, hx, hcost, exists_operationalFeasible_of_bfepTotalCost_le_coe
    (d.toBFEPInstance h) (bound := (d.bound : ℝ)) ?_⟩
  simpa [EReal.coe_natCast] using hcost

end Papers.arxiv_2508_05863
