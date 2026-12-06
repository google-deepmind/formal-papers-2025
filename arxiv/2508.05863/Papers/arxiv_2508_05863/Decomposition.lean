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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2508_05863.CompactModel
public import Papers.arxiv_2508_05863.Properties

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.EReal.Inv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Benders Master, Route Disaggregation, and Approximate Operational Model

Formalizes the exact monotone logic-based Benders master problem (7) and Proposition 4.2,
single-route operational disaggregation (8)–(9), and compact approximate operational model
(10)–(15) from Section 4.2 of Legault, Cabral, and Sun (`arXiv:2508.05863v3`) under standard Lean
axioms:

- **Exact monotone master problem (7) and Proposition 4.2**: indicator function `ind`, period
  support `periodSupport`, monotone optimality cuts `monotoneOptCut` / `monotoneOptCutReal`,
  master feasibility `IsMonotoneMasterFeasible`, epigraph characterization
  `isMonotoneMasterFeasible_iff_operationalValue_le` (Proposition 4.2), and exact equivalence
  `monotoneMasterValue_eq_bfepOptimalValue`.
- **Route disaggregation (8)–(9)**: single-route operational subproblems `IsSingleRouteFeasible` /
  `IsSingleRouteLPFeasible`, compact LP equivalence `isSingleRouteLPFeasible_iff_compact`,
  disaggregated value functions `singleRouteValue` / `singleRouteLPValue`, and the lower-bound
  theorems `sum_singleRouteValue_le_operationalValue` and
  `sum_singleRouteLPValue_le_operationalLPValue`.
- **Approximate operational model (10)–(15)**: average service-level variables
  `ApproxServiceVars` and `approxServiceOfVars`, fleet and charging parameters `alphaBound` /
  `betaBound`, concave capacity profile `convCapProfile` with exact `convexHull ℝ`
  characterization of `conv(hypo(M'_{pr}))` and its horizontal tail, approximate cost
  coefficients, trimmed-schedule construction, and soundness of constraints (10)–(15).

## Main declarations

- `ind`, `BFEPInstance.periodSupport`, `BFEPInstance.monotoneOptCut`,
  `BFEPInstance.monotoneOptCutReal`, `BFEPInstance.IsMonotoneMasterFeasible`,
  `BFEPInstance.monotoneMasterObj`, `BFEPInstance.monotoneMasterValue`,
  `BFEPInstance.monotoneOptCut_sound`, `BFEPInstance.monotoneOptCut_exact`,
  `BFEPInstance.isMonotoneMasterFeasible_iff_operationalValue_le`,
  `BFEPInstance.monotoneMasterValue_eq_bfepOptimalValue`.
- `OpSingleRouteRow`, `BFEPInstance.singleRouteCostVec`, `BFEPInstance.singleRouteCost`,
  `BFEPInstance.singleRouteNegMat`, `BFEPInstance.singleRouteNegRHS`,
  `BFEPInstance.IsSingleRouteFeasible`, `BFEPInstance.IsSingleRouteLPFeasible`,
  `BFEPInstance.singleRouteValue`, `BFEPInstance.singleRouteLPValue`,
  `BFEPInstance.sum_singleRouteValue_le_operationalValue`,
  `BFEPInstance.sum_singleRouteLPValue_le_operationalLPValue`.
- `ApproxServiceVars`, `BFEPInstance.approxServiceOfVars`, `BFEPInstance.alphaBound`,
  `BFEPInstance.betaBound`, `BFEPInstance.approxPeakDemand`, `BFEPInstance.convCapProfile`,
  `BFEPInstance.convCapReal`, `BFEPInstance.convCapHypograph`,
  `BFEPInstance.convCapExtendedHypograph`, `BFEPInstance.approxDepotCost`,
  `BFEPInstance.approxOnRouteCost`, `BFEPInstance.approxConvCost`,
  `BFEPInstance.approxRouteCost`, `BFEPInstance.IsApproxOperationalFeasible`,
  `BFEPInstance.approxOperationalValue`,
  `BFEPInstance.approxOperationalValue_le_operationalLPValue`,
  `BFEPInstance.approxOperationalValue_le_operationalValue`.

## Source correspondence

- `main_revision_arxiv.tex:428-435`: monotone Benders optimality/feasibility
  cuts and master reformulation (7).
- `main_revision_arxiv.tex:437-443` (Proposition 4.2): epigraph equivalence
  (`isMonotoneMasterFeasible_iff_operationalValue_le`).
- `main_revision_arxiv.tex:459-471`:
  single-route operational disaggregation (8)–(9).
- `main_revision_arxiv.tex:479-541` (Eqs. `(10)–(15)`): approximate operational model (10)–(15).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

/-! ### Indicator Function and Decidable Strategic Order -/

/-- Indicator function `1[C] ∈ {0, 1}` of a proposition `c`. -/
def ind (c : Prop) [Decidable c] : ℝ :=
  if c then 1 else 0

lemma ind_def (c : Prop) [Decidable c] : ind c = if c then 1 else 0 := by rfl

@[simp] lemma ind_of_pos {c : Prop} [Decidable c] (hc : c) : ind c = 1 := by
  rw [ind_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h

@[simp] lemma ind_of_neg {c : Prop} [Decidable c] (hc : ¬ c) : ind c = 0 := by
  rw [ind_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc

lemma ind_nonneg (c : Prop) [Decidable c] : 0 ≤ ind c := by
  rw [ind_def]; split_ifs <;> norm_num

lemma ind_le_one (c : Prop) [Decidable c] : ind c ≤ 1 := by
  rw [ind_def]; split_ifs <;> norm_num

/-- Computable decidability of the coordinatewise order on `StrategicState` over finite index
types. -/
scoped instance instDecidableLEStrategicState {R B I J K : Type*} [Fintype R] [Fintype B]
    [Fintype I] [Fintype J] [Fintype K] :
    DecidableRel ((· ≤ ·) : StrategicState R B I J K → StrategicState R B I J K → Prop) :=
  fun _ _ ↦ decidable_of_iff' _ strategicState_le_iff

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-! ### Exact Monotone Master Formulation (7) and Proposition 4.2 -/

namespace BFEPInstance

section MonotoneMaster

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Support `S(Q_p) = {x_p | Q_p(x_p) < +∞}` of the period-`p` operational value function. -/
def periodSupport (p : Fin inst.numPeriods) : Set (StrategicState R B I J K) :=
  {xp | inst.operationalValue p xp < ⊤}

@[simp] lemma mem_periodSupport_iff {p : Fin inst.numPeriods} {xp : StrategicState R B I J K} :
    xp ∈ inst.periodSupport p ↔ inst.operationalValue p xp < ⊤ := Iff.rfl

lemma operationalValue_ne_bot (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.operationalValue p xp ≠ ⊥ := fun hbot ↦ by
  have h0 := inst.operationalValue_nonneg p xp; rw [hbot] at h0; exact absurd h0 (by simp)

lemma mem_periodSupport_iff_exists_feasible {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K} :
    xp ∈ inst.periodSupport p ↔ ∃ y, inst.IsOperationalFeasible p xp y := by
  rw [mem_periodSupport_iff]
  exact ⟨fun hlt ↦ by
      by_contra hno; exact hlt.ne (inst.operationalValue_eq_top_of_infeasible p xp hno),
    fun ⟨y, hy⟩ ↦ (inst.operationalValue_le_cost hy).trans_lt (EReal.coe_lt_top _)⟩

lemma coe_toReal_operationalValue {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    (h : xp ∈ inst.periodSupport p) :
    ((inst.operationalValue p xp).toReal : EReal) = inst.operationalValue p xp :=
  EReal.coe_toReal h.ne (inst.operationalValue_ne_bot p xp)

lemma toReal_operationalValue_nonneg (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    0 ≤ (inst.operationalValue p xp).toReal :=
  EReal.toReal_nonneg (inst.operationalValue_nonneg p xp)

/-- Extended-real monotone optimality cut `D^{IP}_p(x_p; x'_p) = Q_p(x'_p) 1[x_p ≤ x'_p]`
(eq. (7b)). -/
noncomputable def monotoneOptCut (p : Fin inst.numPeriods)
    (x'p xp : StrategicState R B I J K) : EReal :=
  if xp ≤ x'p then inst.operationalValue p x'p else 0

@[simp] lemma monotoneOptCut_apply (p : Fin inst.numPeriods) (x'p xp : StrategicState R B I J K) :
    inst.monotoneOptCut p x'p xp = if xp ≤ x'p then inst.operationalValue p x'p else 0 := by rfl

/-- Real-valued monotone optimality cut on `periodSupport p`. -/
noncomputable def monotoneOptCutReal (p : Fin inst.numPeriods)
    (x'p xp : StrategicState R B I J K) : ℝ :=
  (inst.operationalValue p x'p).toReal * ind (xp ≤ x'p)

@[simp] lemma monotoneOptCutReal_apply (p : Fin inst.numPeriods)
    (x'p xp : StrategicState R B I J K) :
    inst.monotoneOptCutReal p x'p xp =
      (inst.operationalValue p x'p).toReal * ind (xp ≤ x'p) := by rfl

lemma coe_monotoneOptCutReal {p : Fin inst.numPeriods} {x'p : StrategicState R B I J K}
    (hx' : x'p ∈ inst.periodSupport p) (xp : StrategicState R B I J K) :
    (inst.monotoneOptCutReal p x'p xp : EReal) = inst.monotoneOptCut p x'p xp := by
  rw [monotoneOptCutReal_apply, monotoneOptCut_apply, ind_def]
  by_cases hle : xp ≤ x'p
  · simp only [hle, ↓reduceIte, mul_one]
    exact inst.coe_toReal_operationalValue hx'
  · simp [hle]

/-- Soundness of the monotone optimality cut (7b): `D^{IP}_p(x_p; x'_p) ≤ Q_p(x_p)`. -/
theorem monotoneOptCut_sound (p : Fin inst.numPeriods) (x'p xp : StrategicState R B I J K) :
    inst.monotoneOptCut p x'p xp ≤ inst.operationalValue p xp := by
  rw [monotoneOptCut_apply]
  split_ifs with hle
  · exact inst.operationalValue_antitone p hle
  · exact inst.operationalValue_nonneg p xp

/-- Exactness (tightness) of the monotone optimality cut (7b) at `x_p = x'_p`. -/
theorem monotoneOptCut_exact (p : Fin inst.numPeriods) (x'p : StrategicState R B I J K) :
    inst.monotoneOptCut p x'p x'p = inst.operationalValue p x'p := by
  rw [monotoneOptCut_apply]; split_ifs with h; · rfl
  exact absurd (le_refl x'p) h

/-- Feasibility for the exact monotone Benders master problem (7). -/
def IsMonotoneMasterFeasible (x : StrategicPlan R B I J K inst.numPeriods)
    (Θ : Fin inst.numPeriods → ℝ) : Prop :=
  inst.IsStrategicFeasible x ∧
  (∀ p : Fin inst.numPeriods, 0 ≤ Θ p) ∧
  (∀ p : Fin inst.numPeriods, ∀ x'p ∈ inst.periodSupport p,
    inst.monotoneOptCut p x'p (x p) ≤ (Θ p : EReal)) ∧
  (∀ p : Fin inst.numPeriods, ∀ x'p, x'p ∉ inst.periodSupport p → ¬ (x p ≤ x'p))

@[simp] lemma isMonotoneMasterFeasible_iff {x : StrategicPlan R B I J K inst.numPeriods}
    {Θ : Fin inst.numPeriods → ℝ} :
    inst.IsMonotoneMasterFeasible x Θ ↔
      inst.IsStrategicFeasible x ∧
      (∀ p : Fin inst.numPeriods, 0 ≤ Θ p) ∧
      (∀ p : Fin inst.numPeriods, ∀ x'p ∈ inst.periodSupport p,
        inst.monotoneOptCut p x'p (x p) ≤ (Θ p : EReal)) ∧
      (∀ p : Fin inst.numPeriods, ∀ x'p, x'p ∉ inst.periodSupport p → ¬ (x p ≤ x'p)) := Iff.rfl

/-- Proposition 4.2 (`main_revision_arxiv.tex:437-443`): master feasibility holds iff `x` is
strategically feasible and `Q_p(x_p) ≤ Θ_p` for all `p`. -/
theorem isMonotoneMasterFeasible_iff_operationalValue_le
    {x : StrategicPlan R B I J K inst.numPeriods} {Θ : Fin inst.numPeriods → ℝ} :
    inst.IsMonotoneMasterFeasible x Θ ↔
      inst.IsStrategicFeasible x ∧
        ∀ p : Fin inst.numPeriods, inst.operationalValue p (x p) ≤ (Θ p : EReal) := by
  rw [isMonotoneMasterFeasible_iff]
  refine ⟨fun ⟨hx, _, hopt, hfeas⟩ ↦ ⟨hx, fun p ↦ ?_⟩, fun ⟨hx, hle⟩ ↦ ?_⟩
  · have hsup : x p ∈ inst.periodSupport p := by
      by_contra hnot; exact hfeas p (x p) hnot le_rfl
    simpa [inst.monotoneOptCut_exact p (x p)] using hopt p (x p) hsup
  · refine ⟨hx, fun p ↦ EReal.coe_nonneg.mp ((inst.operationalValue_nonneg p (x p)).trans (hle p)),
      fun p x'p _ ↦ (inst.monotoneOptCut_sound p x'p (x p)).trans (hle p),
      fun p x'p hnot hord ↦ hnot ?_⟩
    rw [mem_periodSupport_iff]
    exact ((inst.operationalValue_antitone p hord).trans (hle p)).trans_lt (EReal.coe_lt_top _)

/-- Objective function (7a) of the monotone Benders master problem (`main_revision_arxiv.tex:430`).
-/
def monotoneMasterObj (x : StrategicPlan R B I J K inst.numPeriods)
    (Θ : Fin inst.numPeriods → ℝ) : ℝ :=
  ∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1) *
    (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec + Θ p)

@[simp] lemma monotoneMasterObj_apply (x : StrategicPlan R B I J K inst.numPeriods)
    (Θ : Fin inst.numPeriods → ℝ) :
    inst.monotoneMasterObj x Θ =
      ∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1) *
        (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec + Θ p) := by rfl

/-- Optimal value of the exact monotone Benders master problem (7) (`LBBD_MP`). -/
noncomputable def monotoneMasterValue : EReal :=
  sInf {v : EReal | ∃ x Θ, inst.IsMonotoneMasterFeasible x Θ ∧
    v = (inst.monotoneMasterObj x Θ : EReal)}

lemma monotoneMasterValue_def :
    inst.monotoneMasterValue =
      sInf {v : EReal | ∃ x Θ, inst.IsMonotoneMasterFeasible x Θ ∧
        v = (inst.monotoneMasterObj x Θ : EReal)} := by rfl

private lemma bfepTotalCost_term_ne_bot (x : StrategicPlan R B I J K inst.numPeriods)
    (p : Fin inst.numPeriods) :
    ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
      ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p)) ≠ ⊥ := by
  have hterm : ((inst.discountFactor ^ (p.1 + 1) *
      (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec) : ℝ) : EReal) ≤
      ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
        ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p)) := by
    rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add]
    refine mul_le_mul_of_nonneg_left ?_
      (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le (p.1 + 1)))
    rw [← add_assoc]; exact le_add_of_nonneg_right (inst.operationalValue_nonneg p (x p))
  intro hbot; rw [hbot] at hterm; exact EReal.coe_ne_bot _ (le_bot_iff.mp hterm)

private lemma bfepTotalCost_eq_top_of_not_mem_support
    (x : StrategicPlan R B I J K inst.numPeriods) {p₀ : Fin inst.numPeriods}
    (hnot : x p₀ ∉ inst.periodSupport p₀) :
    inst.bfepTotalCost x = ⊤ := by
  have htop : inst.operationalValue p₀ (x p₀) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  rw [bfepTotalCost_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
  have hterm0 : ((inst.discountFactor ^ (p₀.1 + 1) : ℝ) : EReal) *
      ((inst.periodInvestCost x p₀ : EReal) + inst.periodOperCost p₀ (x p₀)) = ⊤ := by
    rw [periodOperCost_def, htop, EReal.coe_add_top, EReal.coe_add_top,
      EReal.coe_mul_top_of_pos (pow_pos inst.discountFactor_pos (p₀.1 + 1))]
  have hrest_ne_bot : ∀ s : Finset (Fin inst.numPeriods),
      (∑ p ∈ s, ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
        ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p))) ≠ ⊥ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr ⟨inst.bfepTotalCost_term_ne_bot x a, ih⟩
  rw [hterm0, EReal.top_add_of_ne_bot (hrest_ne_bot _)]

/-- Exact equivalence between the monotone Benders master problem (7) and BFEP (1)
(Proposition 4.2). -/
theorem monotoneMasterValue_eq_bfepOptimalValue :
    inst.monotoneMasterValue = inst.bfepOptimalValue := by
  apply le_antisymm
  · rw [bfepOptimalValue_def]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hall : ∀ p : Fin inst.numPeriods, x p ∈ inst.periodSupport p
    · let Θ : Fin inst.numPeriods → ℝ := fun p ↦ (inst.operationalValue p (x p)).toReal
      have hfeas : inst.IsMonotoneMasterFeasible x Θ :=
        inst.isMonotoneMasterFeasible_iff_operationalValue_le.mpr
          ⟨hx, fun p ↦ (inst.coe_toReal_operationalValue (hall p)).ge⟩
      have hobj : (inst.monotoneMasterObj x Θ : EReal) = inst.bfepTotalCost x := by
        rw [monotoneMasterObj_apply, bfepTotalCost_def, ereal_coe_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add, EReal.coe_add, add_assoc,
          inst.coe_toReal_operationalValue (hall p)]
      rw [monotoneMasterValue_def, ← hobj]
      exact sInf_le ⟨x, Θ, hfeas, rfl⟩
    · push Not at hall
      obtain ⟨p₀, hp₀⟩ := hall
      rw [inst.bfepTotalCost_eq_top_of_not_mem_support x hp₀]; exact le_top
  · rw [monotoneMasterValue_def]
    refine le_sInf ?_
    rintro _ ⟨x, Θ, hfeas, rfl⟩
    obtain ⟨hx, hle⟩ := inst.isMonotoneMasterFeasible_iff_operationalValue_le.mp hfeas
    have hcost : inst.bfepTotalCost x ≤ (inst.monotoneMasterObj x Θ : EReal) := by
      rw [bfepTotalCost_def, monotoneMasterObj_apply, ereal_coe_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add, EReal.coe_add, add_assoc]
      refine mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right (hle p) _) _)
        (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le (p.1 + 1)))
    have hmem : inst.bfepOptimalValue ≤ inst.bfepTotalCost x := by
      rw [bfepOptimalValue_def]; exact sInf_le ⟨x, hx, rfl⟩
    exact hmem.trans hcost

end MonotoneMaster

end BFEPInstance

/-! ### Route Disaggregation (8)–(9) -/

/-- Combined row index for the single-route operational problem (8). -/
abbrev OpSingleRouteRow (B I J K : Type*) (cap : B → ℕ) (T : ℕ) : Type _ :=
  OpLinkRow I J K T ⊕ OpRouteRow B J cap T

namespace BFEPInstance

section RouteDisaggregation

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Route-`r` cost vector `c^y_{pr}` in compact form (8a). -/
def singleRouteCostVec (p : Fin inst.numPeriods) (r : R) :
    OpVarIdx B I J K inst.batteryCap inst.numIntervals → ℝ :=
  fun idx ↦ inst.compactCostVec p (r, idx)

@[simp] lemma singleRouteCostVec_apply (p : Fin inst.numPeriods) (r : R)
    (idx : OpVarIdx B I J K inst.batteryCap inst.numIntervals) :
    inst.singleRouteCostVec p r idx = inst.compactCostVec p (r, idx) := by rfl

lemma singleRouteCostVec_nonneg (p : Fin inst.numPeriods) (r : R)
    (idx : OpVarIdx B I J K inst.batteryCap inst.numIntervals) :
    0 ≤ inst.singleRouteCostVec p r idx :=
  inst.compactCostVec_nonneg p (r, idx)

/-- Single-route operational cost `c^y_{pr}^T y_{pr}` of eq. (8a). -/
def singleRouteCost (p : Fin inst.numPeriods) (r : R)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : ℝ :=
  inst.singleRouteCostVec p r ⬝ᵥ y.routeVec inst r

@[simp] lemma singleRouteCost_apply (p : Fin inst.numPeriods) (r : R)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.singleRouteCost p r y = inst.singleRouteCostVec p r ⬝ᵥ y.routeVec inst r := by rfl

lemma singleRouteCost_nonneg (p : Fin inst.numPeriods) (r : R)
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : ∀ idx, 0 ≤ y.routeVec inst r idx) :
    0 ≤ inst.singleRouteCost p r y :=
  Finset.sum_nonneg fun idx _ ↦ mul_nonneg (inst.singleRouteCostVec_nonneg p r idx) (hy idx)

lemma sum_singleRouteCost_eq_operationalCost (p : Fin inst.numPeriods)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    ∑ r : R, inst.singleRouteCost p r y = inst.operationalCost p y := by
  rw [← inst.compactCostVec_dotProduct_eq p y, dotProduct, Fintype.sum_prod_type]; rfl

/-- Explicit sum formula for `singleRouteCost` matching the `r`-th summand of `operationalCost`. -/
lemma singleRouteCost_eq_sum (p : Fin inst.numPeriods) (r : R)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.singleRouteCost p r y =
      (∑ b : B, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
        inst.serviceCost p r b s t * y.w r b s t) +
      (∑ b : B, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
        inst.idleCost p r b s t * y.v r b s t) +
      (∑ b : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
        inst.chargeCost p r b i k s t * y.z r b i k s t) +
      (∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
        inst.onRouteCost p r j t * y.wTilde r j t) +
      (∑ t : ZMod inst.numIntervals, inst.convCost p r t * y.wHat r t) := by
  let yOnly : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ :=
    { w := fun r' b s t ↦ if r' = r then y.w r b s t else 0
      v := fun r' b s t ↦ if r' = r then y.v r b s t else 0
      z := fun r' b i k s t ↦ if r' = r then y.z r b i k s t else 0
      wTilde := fun r' j t ↦ if r' = r then y.wTilde r j t else 0
      wHat := fun r' t ↦ if r' = r then y.wHat r t else 0 }
  have hsum := inst.sum_singleRouteCost_eq_operationalCost p yOnly
  have hL : ∑ r' : R, inst.singleRouteCost p r' yOnly = inst.singleRouteCost p r y := by
    rw [Finset.sum_eq_single r]
    · exact Finset.sum_congr rfl fun idx _ ↦ by cases idx <;> simp [yOnly]
    · intro r' _ hne; exact Finset.sum_eq_zero fun idx _ ↦ by cases idx <;> simp [yOnly, hne]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  rw [← hL, hsum, operationalCost_apply, Finset.sum_eq_single r]
  · simp [yOnly]
  · intro r' _ hne; simp [yOnly, hne]
  · intro hm; exact absurd (Finset.mem_univ r) hm

/-- Negated constraint matrix for the single-route LP subproblem (8b)–(8c). -/
def singleRouteNegMat (r : R) :
    Matrix (OpSingleRouteRow B I J K inst.batteryCap inst.numIntervals)
      (OpVarIdx B I J K inst.batteryCap inst.numIntervals) ℝ :=
  Matrix.of fun row col ↦ match row with
    | .inl lrow => -(inst.linkingMat r lrow col)
    | .inr rrow => -(inst.routeMat r rrow col)

lemma singleRouteNegMat_def (r : R) (row col) :
    inst.singleRouteNegMat r row col = match row with
      | .inl lrow => -(inst.linkingMat r lrow col)
      | .inr rrow => -(inst.routeMat r rrow col) := by rfl

/-- Negated RHS for the single-route LP subproblem (8b)–(8c). -/
def singleRouteNegRHS (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R) :
    OpSingleRouteRow B I J K inst.batteryCap inst.numIntervals → ℝ
  | .inl lrow => -(inst.linkingRHS xp lrow)
  | .inr rrow => -(inst.routeRHS p xp r rrow)

lemma singleRouteNegRHS_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (r : R) (row) :
    inst.singleRouteNegRHS p xp r row = match row with
      | .inl lrow => -(inst.linkingRHS xp lrow)
      | .inr rrow => -(inst.routeRHS p xp r rrow) := by rfl

/-- Single-route LP operational feasibility (8b)–(8c) with nonnegativity on route `r`. -/
def IsSingleRouteLPFeasible (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : Prop :=
  (∀ idx, 0 ≤ y.routeVec inst r idx) ∧
  (∀ lrow, (inst.linkingMat r *ᵥ y.routeVec inst r) lrow ≤ inst.linkingRHS xp lrow) ∧
  (∀ rrow, (inst.routeMat r *ᵥ y.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow)

@[simp] lemma isSingleRouteLPFeasible_iff {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K} {r : R}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} :
    inst.IsSingleRouteLPFeasible p xp r y ↔
      (∀ idx, 0 ≤ y.routeVec inst r idx) ∧
      (∀ lrow, (inst.linkingMat r *ᵥ y.routeVec inst r) lrow ≤ inst.linkingRHS xp lrow) ∧
      (∀ rrow, (inst.routeMat r *ᵥ y.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow) := Iff.rfl

/-- Single-route integer operational feasibility (8b)–(8c). -/
def IsSingleRouteFeasible (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  (∀ lrow, (inst.linkingMat r *ᵥ y.toReal.routeVec inst r) lrow ≤ inst.linkingRHS xp lrow) ∧
  (∀ rrow, (inst.routeMat r *ᵥ y.toReal.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow)

@[simp] lemma isSingleRouteFeasible_iff {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K} {r : R}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ} :
    inst.IsSingleRouteFeasible p xp r y ↔
      (∀ lrow, (inst.linkingMat r *ᵥ y.toReal.routeVec inst r) lrow ≤ inst.linkingRHS xp lrow) ∧
      (∀ rrow, (inst.routeMat r *ᵥ y.toReal.routeVec inst r) rrow ≤
        inst.routeRHS p xp r rrow) := Iff.rfl

lemma IsSingleRouteFeasible.toLP {inst : BFEPInstance R B I J K}
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {r : R} {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsSingleRouteFeasible p xp r y) :
    inst.IsSingleRouteLPFeasible p xp r y.toReal := by
  refine ⟨fun idx ↦ ?_, hy.1, hy.2⟩
  cases idx <;> simp [OperationalVars.routeVec_w, OperationalVars.routeVec_v,
    OperationalVars.routeVec_z, OperationalVars.routeVec_wTilde, OperationalVars.routeVec_wHat]

/-- Equivalence between `IsSingleRouteLPFeasible` and standard inequality LP feasibility. -/
theorem isSingleRouteLPFeasible_iff_compact (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) (r : R)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.IsSingleRouteLPFeasible p xp r y ↔
      LinearProgramming.IsIneqPrimalFeasible (inst.singleRouteNegMat r)
        (inst.singleRouteNegRHS p xp r) (y.routeVec inst r) := by
  rw [isSingleRouteLPFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  have hL : ∀ lrow, (inst.singleRouteNegMat r *ᵥ y.routeVec inst r) (.inl lrow) =
      -((inst.linkingMat r *ᵥ y.routeVec inst r) lrow) := fun lrow ↦ by
    simp [Matrix.mulVec, dotProduct, singleRouteNegMat_def, Finset.sum_neg_distrib]
  have hR : ∀ rrow, (inst.singleRouteNegMat r *ᵥ y.routeVec inst r) (.inr rrow) =
      -((inst.routeMat r *ᵥ y.routeVec inst r) rrow) := fun rrow ↦ by
    simp [Matrix.mulVec, dotProduct, singleRouteNegMat_def, Finset.sum_neg_distrib]
  refine ⟨fun ⟨hn, hl, hr⟩ ↦ ⟨fun row ↦ ?_, hn⟩,
    fun ⟨hrow, hn⟩ ↦ ⟨hn, fun lrow ↦ ?_, fun rrow ↦ ?_⟩⟩
  · rcases row with lrow | rrow
    · rw [hL, singleRouteNegRHS_def]; linarith [hl lrow]
    · rw [hR, singleRouteNegRHS_def]; linarith [hr rrow]
  · have h := hrow (.inl lrow); rw [hL, singleRouteNegRHS_def] at h; linarith
  · have h := hrow (.inr rrow); rw [hR, singleRouteNegRHS_def] at h; linarith

/-- Every multi-route LP-feasible operational plan is feasible for each single-route subproblem
(8b)–(8c), using nonnegativity of `linkingMat`. -/
theorem IsOperationalLPFeasible.toSingleRoute {inst : BFEPInstance R B I J K}
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) (r : R) :
    inst.IsSingleRouteLPFeasible p xp r y := by
  have hc := (inst.isOperationalLPFeasible_iff_compact p xp y).mp hy
  rw [LinearProgramming.isIneqPrimalFeasible_iff] at hc
  refine ⟨fun idx ↦ hc.2 (r, idx), fun lrow ↦ ?_, fun rrow ↦ ?_⟩
  · have hsum := hc.1 (.inl lrow)
    rw [compactNegRHS_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hsum
    have hneg : ∑ r' : R, ∑ idx, inst.compactNegMat (.inl lrow) (r', idx) *
        y.routeVec inst r' idx =
        -(∑ r' : R, (inst.linkingMat r' *ᵥ y.routeVec inst r') lrow) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [compactNegMat_def]; ring
    rw [hneg] at hsum
    have htot : ∑ r' : R, (inst.linkingMat r' *ᵥ y.routeVec inst r') lrow ≤
        inst.linkingRHS xp lrow := by linarith
    have hterm_nonneg : ∀ r' : R, 0 ≤ (inst.linkingMat r' *ᵥ y.routeVec inst r') lrow :=
      fun r' ↦ Finset.sum_nonneg fun idx _ ↦
        mul_nonneg (inst.linkingMat_nonneg r' lrow idx) (hc.2 (r', idx))
    exact (Finset.single_le_sum (fun r' _ ↦ hterm_nonneg r') (Finset.mem_univ r)).trans htot
  · have hrow := hc.1 (.inr (r, rrow))
    rw [compactNegRHS_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hrow
    have hcol : ∑ r' : R, ∑ idx, inst.compactNegMat (.inr (r, rrow)) (r', idx) *
        y.routeVec inst r' idx = -(inst.routeMat r *ᵥ y.routeVec inst r) rrow := by
      rw [Finset.sum_eq_single r]
      · simp [compactNegMat_def, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      · intro r' _ hne; simp [compactNegMat_def, hne]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [hcol] at hrow; linarith

/-- Every multi-route integer-feasible operational plan is feasible for each single-route
subproblem (8). -/
theorem IsOperationalFeasible.toSingleRoute {inst : BFEPInstance R B I J K}
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) (r : R) :
    inst.IsSingleRouteFeasible p xp r y :=
  let hlp := hy.toLP.toSingleRoute r; ⟨hlp.2.1, hlp.2.2⟩

/-- Single-route integer operational value `\widetilde{Q}_{pr}(x_p) ∈ EReal` (8a). -/
noncomputable def singleRouteValue (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (r : R) : EReal :=
  sInf ((fun y ↦ (inst.singleRouteCost p r y.toReal : EReal)) ''
    {y | inst.IsSingleRouteFeasible p xp r y})

lemma singleRouteValue_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R) :
    inst.singleRouteValue p xp r =
      sInf ((fun y ↦ (inst.singleRouteCost p r y.toReal : EReal)) ''
        {y | inst.IsSingleRouteFeasible p xp r y}) := by rfl

/-- Single-route LP-relaxation value `\widetilde{Q}_{pr}^{\mathrm{LP}}(x_p) ∈ EReal`. -/
noncomputable def singleRouteLPValue (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (r : R) : EReal :=
  sInf ((fun y ↦ (inst.singleRouteCost p r y : EReal)) ''
    {y | inst.IsSingleRouteLPFeasible p xp r y})

lemma singleRouteLPValue_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R) :
    inst.singleRouteLPValue p xp r =
      sInf ((fun y ↦ (inst.singleRouteCost p r y : EReal)) ''
        {y | inst.IsSingleRouteLPFeasible p xp r y}) := by rfl

lemma singleRouteLPValue_le_singleRouteValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) (r : R) :
    inst.singleRouteLPValue p xp r ≤ inst.singleRouteValue p xp r := by
  rw [singleRouteLPValue_def, singleRouteValue_def]
  exact sInf_le_sInf fun _ ⟨y, hy, h⟩ ↦ ⟨y.toReal, hy.toLP, h⟩

/-- Route-disaggregated integer lower bound: `∑_r \widetilde{Q}_{pr}(x_p) ≤ Q_p(x_p)` (8)–(9). -/
theorem sum_singleRouteValue_le_operationalValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) :
    ∑ r : R, inst.singleRouteValue p xp r ≤ inst.operationalValue p xp := by
  rw [operationalValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [← inst.sum_singleRouteCost_eq_operationalCost p y.toReal, ereal_coe_sum]
  exact Finset.sum_le_sum fun r _ ↦ sInf_le ⟨y, hy.toSingleRoute r, rfl⟩

/-- Route-disaggregated LP lower bound:
`∑_r \widetilde{Q}_{pr}^{\mathrm{LP}}(x_p) ≤ Q_p^{\mathrm{LP}}(x_p)`. -/
theorem sum_singleRouteLPValue_le_operationalLPValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) :
    ∑ r : R, inst.singleRouteLPValue p xp r ≤ inst.operationalLPValue p xp := by
  rw [operationalLPValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [← inst.sum_singleRouteCost_eq_operationalCost p y, ereal_coe_sum]
  exact Finset.sum_le_sum fun r _ ↦ sInf_le ⟨y, hy.toSingleRoute r, rfl⟩

/-- Validity of the disaggregated cost relation (9) (`Θ_p = ∑_r θ_{pr}`). -/
theorem sum_le_operationalValue_of_singleRoute_le (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) {θ : R → ℝ}
    (hθ : ∀ r : R, (θ r : EReal) ≤ inst.singleRouteValue p xp r) :
    ((∑ r : R, θ r : ℝ) : EReal) ≤ inst.operationalValue p xp := by
  rw [ereal_coe_sum]
  exact (Finset.sum_le_sum fun r _ ↦ hθ r).trans
    (inst.sum_singleRouteValue_le_operationalValue p xp)

end RouteDisaggregation

end BFEPInstance

/-! ### Approximate Operational Model (10)–(15) -/

/-- Auxiliary average service-level variables `ω = (\bar{ω}, \widetilde{ω}, \widehat{ω})`
(`main_revision_arxiv.tex:479`). -/
@[ext]
structure ApproxServiceVars (R B : Type*) where
  /-- Average depot BEB service level `\bar{\omega}_{rb}` on route `r` for type `b`. -/
  omegaBar : R → B → ℝ
  /-- Average on-route BEB service level `\widetilde{\omega}_r` on route `r`. -/
  omegaTilde : R → ℝ
  /-- Average conventional bus service level `\widehat{\omega}_r` on route `r`. -/
  omegaHat : R → ℝ

/-- Coordinatewise nonnegativity of `ApproxServiceVars`. -/
def ApproxServiceVars.Nonneg {R B : Type*} (ω : ApproxServiceVars R B) : Prop :=
  (∀ r b, 0 ≤ ω.omegaBar r b) ∧ (∀ r, 0 ≤ ω.omegaTilde r) ∧ (∀ r, 0 ≤ ω.omegaHat r)

@[simp] lemma approxServiceVars_nonneg_iff {R B : Type*} {ω : ApproxServiceVars R B} :
    ω.Nonneg ↔ (∀ r b, 0 ≤ ω.omegaBar r b) ∧ (∀ r, 0 ≤ ω.omegaTilde r) ∧
      (∀ r, 0 ≤ ω.omegaHat r) := Iff.rfl

namespace BFEPInstance

section ApproximateModel

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

private lemma numIntervals_cast_pos : (0 : ℝ) < (inst.numIntervals : ℝ) :=
  Nat.cast_pos.mpr inst.numIntervals_pos

/-- Average service-level variables induced by a real operational plan `y`
(`main_revision_arxiv.tex:479`). -/
noncomputable def approxServiceOfVars
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    ApproxServiceVars R B where
  omegaBar r b := (1 / (inst.numIntervals : ℝ)) *
    ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t
  omegaTilde r := (1 / (inst.numIntervals : ℝ)) *
    ∑ t : ZMod inst.numIntervals, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t
  omegaHat r := (1 / (inst.numIntervals : ℝ)) *
    ∑ t : ZMod inst.numIntervals, y.wHat r t

@[simp] lemma approxServiceOfVars_omegaBar
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R) (b : B) :
    (inst.approxServiceOfVars y).omegaBar r b = (1 / (inst.numIntervals : ℝ)) *
      ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t := by rfl

@[simp] lemma approxServiceOfVars_omegaTilde
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R) :
    (inst.approxServiceOfVars y).omegaTilde r = (1 / (inst.numIntervals : ℝ)) *
      ∑ t : ZMod inst.numIntervals, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t := by rfl

@[simp] lemma approxServiceOfVars_omegaHat
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) (r : R) :
    (inst.approxServiceOfVars y).omegaHat r = (1 / (inst.numIntervals : ℝ)) *
      ∑ t : ZMod inst.numIntervals, y.wHat r t := by rfl

lemma approxServiceOfVars_nonneg
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : OperationalVars.Nonneg inst y) :
    (inst.approxServiceOfVars y).Nonneg := by
  rw [operationalVars_nonneg_iff] at hy
  have hT : 0 ≤ 1 / (inst.numIntervals : ℝ) := by positivity
  exact ⟨fun r b ↦ mul_nonneg hT (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
      hy.1 r b s t),
    fun r ↦ mul_nonneg hT (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
      hy.2.2.2.1 r j t),
    fun r ↦ mul_nonneg hT (Finset.sum_nonneg fun t _ ↦ hy.2.2.2.2 r t)⟩

/-- Maximum service-time fraction `α_{rb} = max_{i,k,s} (s_b - s) / (s_b - s + κ_{rbiks})`
of a depot BEB (`main_revision_arxiv.tex:504`). -/
noncomputable def alphaBound (r : R) (b : B) : ℝ :=
  if h : (Finset.univ : Finset (I × K × Fin (inst.batteryCap b))).Nonempty then
    Finset.univ.sup' h fun q : I × K × Fin (inst.batteryCap b) ↦
      ((inst.batteryCap b - q.2.2.1 : ℕ) : ℝ) /
        (((inst.batteryCap b - q.2.2.1 : ℕ) : ℝ) + (inst.chargeTime r b q.1 q.2.1 q.2.2 : ℝ))
  else 0

lemma le_alphaBound (r : R) (b : B) (i : I) (k : K)
    (s : Fin (inst.batteryCap b)) :
    ((inst.batteryCap b - s.1 : ℕ) : ℝ) /
      (((inst.batteryCap b - s.1 : ℕ) : ℝ) + (inst.chargeTime r b i k s : ℝ)) ≤
      inst.alphaBound r b := by
  have h : (Finset.univ : Finset (I × K × Fin (inst.batteryCap b))).Nonempty :=
    ⟨(i, k, s), Finset.mem_univ _⟩
  simp only [alphaBound, h, ↓reduceDIte]
  exact Finset.le_sup' (f := fun q : I × K × Fin (inst.batteryCap b) ↦
    ((inst.batteryCap b - q.2.2.1 : ℕ) : ℝ) /
      (((inst.batteryCap b - q.2.2.1 : ℕ) : ℝ) + (inst.chargeTime r b q.1 q.2.1 q.2.2 : ℝ)))
    (Finset.mem_univ (i, k, s))

lemma alphaBound_nonneg (r : R) (b : B) : 0 ≤ inst.alphaBound r b := by
  by_cases h : (Finset.univ : Finset (I × K × Fin (inst.batteryCap b))).Nonempty
  · obtain ⟨⟨i, k, s⟩, _⟩ := h
    exact le_trans (by positivity) (inst.le_alphaBound r b i k s)
  · simp [alphaBound, h]

/-- Maximum battery states regained per interval `β_{ik} = max_{r,b,s} (s_b - s) / κ_{rbiks}`
at depot `i`, charger type `k` (`main_revision_arxiv.tex:522`). -/
noncomputable def betaBound (i : I) (k : K) : ℝ :=
  if h : (Finset.univ : Finset (R × Σ b : B, Fin (inst.batteryCap b))).Nonempty then
    Finset.univ.sup' h fun q : R × Σ b : B, Fin (inst.batteryCap b) ↦
      ((inst.batteryCap q.2.1 - q.2.2.1 : ℕ) : ℝ) / (inst.chargeTime q.1 q.2.1 i k q.2.2 : ℝ)
  else 0

lemma le_betaBound (i : I) (k : K) (r : R) (b : B)
    (s : Fin (inst.batteryCap b)) :
    ((inst.batteryCap b - s.1 : ℕ) : ℝ) / (inst.chargeTime r b i k s : ℝ) ≤
      inst.betaBound i k := by
  have h : (Finset.univ : Finset (R × Σ b : B, Fin (inst.batteryCap b))).Nonempty :=
    ⟨(r, ⟨b, s⟩), Finset.mem_univ _⟩
  simp only [betaBound, h, ↓reduceDIte]
  exact Finset.le_sup' (f := fun q : R × Σ b' : B, Fin (inst.batteryCap b') ↦
    ((inst.batteryCap q.2.1 - q.2.2.1 : ℕ) : ℝ) / (inst.chargeTime q.1 q.2.1 i k q.2.2 : ℝ))
    (Finset.mem_univ (r, ⟨b, s⟩))

lemma betaBound_nonneg (i : I) (k : K) : 0 ≤ inst.betaBound i k := by
  by_cases h : (Finset.univ : Finset (R × Σ b : B, Fin (inst.batteryCap b))).Nonempty
  · obtain ⟨⟨r, ⟨b, s⟩⟩, _⟩ := h
    exact le_trans (by positivity) (inst.le_betaBound i k r b s)
  · simp [betaBound, h]

/-- Peak demand `max_{t ∈ T} d^{pt}_r` on route `r` in period `p`. -/
def approxPeakDemand (p : Fin inst.numPeriods) (r : R) : ℕ :=
  Finset.univ.sup fun t : ZMod inst.numIntervals ↦ inst.demand p r t

lemma demand_le_approxPeakDemand (p : Fin inst.numPeriods) (r : R)
    (t : ZMod inst.numIntervals) : inst.demand p r t ≤ inst.approxPeakDemand p r :=
  Finset.le_sup (f := fun t' : ZMod inst.numIntervals ↦ inst.demand p r t') (Finset.mem_univ t)

/-- Concave service-capacity profile `σ_{pr}(m) = (1/T) ∑_t min(d^{pt}_r, m)`
(`main_revision_arxiv.tex:532`). -/
noncomputable def convCapProfile (p : Fin inst.numPeriods) (r : R) (m : ℕ) : ℝ :=
  (1 / (inst.numIntervals : ℝ)) *
    ∑ t : ZMod inst.numIntervals, (min (inst.demand p r t) m : ℝ)

lemma convCapProfile_def (p : Fin inst.numPeriods) (r : R) (m : ℕ) :
    inst.convCapProfile p r m = (1 / (inst.numIntervals : ℝ)) *
      ∑ t : ZMod inst.numIntervals, (min (inst.demand p r t) m : ℝ) := by rfl

/-- Real-argument piecewise-linear concave extension `u ↦ (1/T) ∑_t min(d^{pt}_r, u)`. -/
noncomputable def convCapReal (p : Fin inst.numPeriods) (r : R) (u : ℝ) : ℝ :=
  (1 / (inst.numIntervals : ℝ)) *
    ∑ t : ZMod inst.numIntervals, min (inst.demand p r t : ℝ) u

lemma convCapReal_def (p : Fin inst.numPeriods) (r : R) (u : ℝ) :
    inst.convCapReal p r u = (1 / (inst.numIntervals : ℝ)) *
      ∑ t : ZMod inst.numIntervals, min (inst.demand p r t : ℝ) u := by rfl

@[simp] lemma convCapReal_natCast (p : Fin inst.numPeriods) (r : R) (m : ℕ) :
    inst.convCapReal p r (m : ℝ) = inst.convCapProfile p r m := by rfl

/-- Hypograph `hypo(M'_{pr})` over `0 ≤ m ≤ peakDemand` (eq. (14),
`main_revision_arxiv.tex:532-535`). -/
def convCapHypograph (p : Fin inst.numPeriods) (r : R) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ m : ℕ, m ≤ inst.approxPeakDemand p r ∧
    q.1 = (m : ℝ) ∧ q.2 ≤ inst.convCapProfile p r m}

@[simp] lemma mem_convCapHypograph_iff {p : Fin inst.numPeriods} {r : R} {q : ℝ × ℝ} :
    q ∈ inst.convCapHypograph p r ↔ ∃ m : ℕ, m ≤ inst.approxPeakDemand p r ∧
      q.1 = (m : ℝ) ∧ q.2 ≤ inst.convCapProfile p r m := Iff.rfl

/-- Horizontally extended hypograph `hypo(M'_{pr})` over all `m : ℕ` (including the horizontal
tail `m ≥ peakDemand`). -/
def convCapExtendedHypograph (p : Fin inst.numPeriods) (r : R) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ m : ℕ, q.1 = (m : ℝ) ∧ q.2 ≤ inst.convCapProfile p r m}

@[simp] lemma mem_convCapExtendedHypograph_iff {p : Fin inst.numPeriods} {r : R} {q : ℝ × ℝ} :
    q ∈ inst.convCapExtendedHypograph p r ↔
      ∃ m : ℕ, q.1 = (m : ℝ) ∧ q.2 ≤ inst.convCapProfile p r m := Iff.rfl

private lemma convCapReal_concave (p : Fin inst.numPeriods) (r : R) {u₁ u₂ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * inst.convCapReal p r u₁ + b * inst.convCapReal p r u₂ ≤
      inst.convCapReal p r (a * u₁ + b * u₂) := by
  rw [convCapReal_def, convCapReal_def, convCapReal_def]
  have hrew : a * ((1 / (inst.numIntervals : ℝ)) * ∑ t, min (inst.demand p r t : ℝ) u₁) +
      b * ((1 / (inst.numIntervals : ℝ)) * ∑ t, min (inst.demand p r t : ℝ) u₂) =
      (1 / (inst.numIntervals : ℝ)) * ∑ t : ZMod inst.numIntervals,
        (a * min (inst.demand p r t : ℝ) u₁ + b * min (inst.demand p r t : ℝ) u₂) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ le_min ?_ ?_) (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (inst.demand p r t : ℝ) u₁) ha,
      mul_le_mul_of_nonneg_left (min_le_left (inst.demand p r t : ℝ) u₂) hb]
  · linarith [mul_le_mul_of_nonneg_left (min_le_right (inst.demand p r t : ℝ) u₁) ha,
      mul_le_mul_of_nonneg_left (min_le_right (inst.demand p r t : ℝ) u₂) hb]

private lemma convCapReal_unit_interp (p : Fin inst.numPeriods) (r : R) (m : ℕ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    inst.convCapReal p r ((1 - θ) * (m : ℝ) + θ * ((m + 1 : ℕ) : ℝ)) =
      (1 - θ) * inst.convCapProfile p r m + θ * inst.convCapProfile p r (m + 1) := by
  rw [convCapReal_def, ← inst.convCapReal_natCast p r m, ← inst.convCapReal_natCast p r (m + 1),
    convCapReal_def, convCapReal_def]
  have hsum : ∑ t : ZMod inst.numIntervals,
      min (inst.demand p r t : ℝ) ((1 - θ) * (m : ℝ) + θ * ((m + 1 : ℕ) : ℝ)) =
      (1 - θ) * (∑ t, min (inst.demand p r t : ℝ) (m : ℝ)) +
      θ * (∑ t, min (inst.demand p r t : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hdm : inst.demand p r t ≤ m
    · have h1' : (inst.demand p r t : ℝ) ≤ m := Nat.cast_le.mpr hdm
      have h2' : (inst.demand p r t : ℝ) ≤ (m + 1 : ℕ) := by push_cast; linarith
      rw [min_eq_left (by push_cast; nlinarith), min_eq_left h1', min_eq_left h2']; ring
    · have h2' : ((m + 1 : ℕ) : ℝ) ≤ inst.demand p r t := Nat.cast_le.mpr (by omega)
      have h1' : (m : ℝ) ≤ inst.demand p r t := by push_cast at h2'; linarith
      rw [min_eq_right (by push_cast at h2' ⊢; nlinarith), min_eq_right h1', min_eq_right h2']
  rw [hsum]; ring

private lemma mem_convexHull_of_unit_pts {p : Fin inst.numPeriods} {r : R} {S : Set (ℝ × ℝ)}
    {u v : ℝ} (hu0 : 0 ≤ u) (hv : v ≤ inst.convCapReal p r u)
    (hS : ∀ k : ℕ, k ≤ ⌊u⌋₊ + 1 → ∀ y ≤ inst.convCapProfile p r k, ((k : ℝ), y) ∈ S) :
    (u, v) ∈ convexHull ℝ S := by
  let m : ℕ := ⌊u⌋₊
  have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu0
  have hm_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  let θ : ℝ := u - (m : ℝ)
  have hu_eq : (1 - θ) * (m : ℝ) + θ * ((m + 1 : ℕ) : ℝ) = u := by
    push_cast; simp only [θ]; ring
  let δ : ℝ := inst.convCapReal p r u - v
  have hp₁ : ((m : ℝ), inst.convCapProfile p r m - δ) ∈ S := hS m (by omega) _ (by linarith)
  have hp₂ : (((m + 1 : ℕ) : ℝ), inst.convCapProfile p r (m + 1) - δ) ∈ S :=
    hS (m + 1) le_rfl _ (by linarith)
  have hcomb : (1 - θ) • ((m : ℝ), inst.convCapProfile p r m - δ) +
      θ • (((m + 1 : ℕ) : ℝ), inst.convCapProfile p r (m + 1) - δ) = (u, v) := by
    ext
    · simpa [smul_eq_mul] using hu_eq
    · have hi := inst.convCapReal_unit_interp p r m (by linarith : 0 ≤ θ) (by linarith : θ ≤ 1)
      rw [hu_eq] at hi; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, δ]; linarith
  rw [← hcomb]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hp₂)
    (by linarith) (by linarith) (by ring)

/-- Exact characterization of `conv(hypo(M'_{pr}))` on `[0, peakDemand]` via `convCapReal`. -/
theorem mem_convexHull_convCapHypograph_iff {p : Fin inst.numPeriods} {r : R} {q : ℝ × ℝ} :
    q ∈ convexHull ℝ (inst.convCapHypograph p r) ↔
      0 ≤ q.1 ∧ q.1 ≤ (inst.approxPeakDemand p r : ℝ) ∧ q.2 ≤ inst.convCapReal p r q.1 := by
  refine ⟨fun hq ↦ ?_, fun ⟨hu0, huD, hv⟩ ↦ ?_⟩
  · let S : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ (inst.approxPeakDemand p r : ℝ) ∧
      z.2 ≤ inst.convCapReal p r z.1}
    have hconv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith [hx.1, hy.1]
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1]
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
          (mul_le_mul_of_nonneg_left hy.2.2 hb)).trans (inst.convCapReal_concave p r ha hb hab)
    have hsub : inst.convCapHypograph p r ⊆ S := fun z ⟨m, hm, h1, h2⟩ ↦
      ⟨h1 ▸ Nat.cast_nonneg m, h1 ▸ Nat.cast_le.mpr hm, by simpa [h1] using h2⟩
    exact convexHull_min hsub hconv hq
  · rcases q with ⟨u, v⟩
    rcases eq_or_lt_of_le huD with rfl | hlt
    · exact subset_convexHull ℝ _ ⟨inst.approxPeakDemand p r, le_rfl, rfl, by simpa using hv⟩
    · have hm1 : ⌊u⌋₊ + 1 ≤ inst.approxPeakDemand p r := by
        have : ⌊u⌋₊ < inst.approxPeakDemand p r := Nat.cast_lt.mp ((Nat.floor_le hu0).trans_lt hlt)
        omega
      exact inst.mem_convexHull_of_unit_pts hu0 hv fun k hk y hy ↦ ⟨k, hk.trans hm1, rfl, hy⟩

/-- Exact characterization of the horizontally extended upper envelope `conv(hypo(M'_{pr}))`
over all `u ≥ 0`. -/
theorem mem_convexHull_convCapExtendedHypograph_iff {p : Fin inst.numPeriods} {r : R}
    {q : ℝ × ℝ} :
    q ∈ convexHull ℝ (inst.convCapExtendedHypograph p r) ↔
      0 ≤ q.1 ∧ q.2 ≤ inst.convCapReal p r q.1 := by
  refine ⟨fun hq ↦ ?_, fun ⟨hu0, hv⟩ ↦ ?_⟩
  · let S : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.2 ≤ inst.convCapReal p r z.1}
    have hconv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith [hx.1, hy.1]
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)).trans (inst.convCapReal_concave p r ha hb hab)
    have hsub : inst.convCapExtendedHypograph p r ⊆ S := fun z ⟨m, h1, h2⟩ ↦
      ⟨h1 ▸ Nat.cast_nonneg m, by simpa [h1] using h2⟩
    exact convexHull_min hsub hconv hq
  · rcases q with ⟨u, v⟩
    exact inst.mem_convexHull_of_unit_pts hu0 hv fun k _ y hy ↦ ⟨k, rfl, hy⟩

/-- Lower-bound depot BEB operating cost coefficient `c^{\bar{\omega}}_{prb}`
(`main_revision_arxiv.tex:537`). -/
noncomputable def approxDepotCost (p : Fin inst.numPeriods) (r : R)
    (b : B) : ℝ :=
  have : Nonempty (ZMod inst.numIntervals × Fin (inst.batteryCap b)) :=
    ⟨(0, ⟨0, inst.batteryCap_pos b⟩)⟩
  (inst.numIntervals : ℝ) *
    (Finset.univ.inf' Finset.univ_nonempty
      (fun q : ZMod inst.numIntervals × Fin (inst.batteryCap b) ↦
        inst.serviceCost p r b q.2 q.1) +
    if h : (Finset.univ : Finset (ZMod inst.numIntervals × I × K ×
        Fin (inst.batteryCap b))).Nonempty then
      Finset.univ.inf' h
        (fun q : ZMod inst.numIntervals × I × K × Fin (inst.batteryCap b) ↦
          inst.chargeCost p r b q.2.1 q.2.2.1 q.2.2.2 q.1 /
            ((inst.batteryCap b - q.2.2.2.1 : ℕ) : ℝ))
    else 0)

/-- Lower-bound on-route BEB operating cost coefficient `c^{\widetilde{\omega}}_{pr}`
(`main_revision_arxiv.tex:537`; `0` if route `r` has no connected terminals). -/
noncomputable def approxOnRouteCost (p : Fin inst.numPeriods) (r : R) : ℝ :=
  if h : (inst.terminalsOf r).Nonempty then
    (inst.numIntervals : ℝ) *
      (Finset.univ ×ˢ inst.terminalsOf r).inf'
        (Finset.Nonempty.product Finset.univ_nonempty h)
        (fun q : ZMod inst.numIntervals × J ↦ inst.onRouteCost p r q.2 q.1)
  else 0

/-- Lower-bound conventional bus operating cost coefficient `c^{\widehat{\omega}}_{pr}`
(`main_revision_arxiv.tex:537`). -/
noncomputable def approxConvCost (p : Fin inst.numPeriods) (r : R) : ℝ :=
  (inst.numIntervals : ℝ) *
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : ZMod inst.numIntervals ↦ inst.convCost p r t)

/-- Approximate route operational cost RHS of Eq. `(15)` (`main_revision_arxiv.tex:538-541`). -/
noncomputable def approxRouteCost (p : Fin inst.numPeriods) (r : R)
    (ω : ApproxServiceVars R B) : ℝ :=
  (∑ b : B, inst.approxDepotCost p r b * ω.omegaBar r b) +
    inst.approxOnRouteCost p r * ω.omegaTilde r +
    inst.approxConvCost p r * ω.omegaHat r

@[simp] lemma approxRouteCost_apply (p : Fin inst.numPeriods) (r : R)
    (ω : ApproxServiceVars R B) :
    inst.approxRouteCost p r ω =
      (∑ b : B, inst.approxDepotCost p r b * ω.omegaBar r b) +
        inst.approxOnRouteCost p r * ω.omegaTilde r +
        inst.approxConvCost p r * ω.omegaHat r := by rfl

/-- Feasible set `Ω_p(x_p)` of the approximate operational model combining (10)–(14). -/
def IsApproxOperationalFeasible
    (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (ω : ApproxServiceVars R B) : Prop :=
  ω.Nonneg ∧
  (∀ r : R, (1 / (inst.numIntervals : ℝ)) *
    (∑ t : ZMod inst.numIntervals, (inst.demand p r t : ℝ)) ≤
      (∑ b : B, ω.omegaBar r b) + ω.omegaTilde r + ω.omegaHat r) ∧
  (∀ r : R, ∀ b : B, ω.omegaBar r b ≤ inst.alphaBound r b * (xp.depotBeb r b : ℝ)) ∧
  (∀ r : R, ω.omegaTilde r ≤ (xp.onRouteBeb r : ℝ)) ∧
  (∀ r : R, ω.omegaHat r ≤ (xp.convBus r : ℝ)) ∧
  (∀ r : R, ω.omegaTilde r ≤
    ∑ j ∈ inst.terminalsOf r, inst.fastSharing * (xp.termCharger j : ℝ)) ∧
  (∑ r : R, ω.omegaTilde r ≤ ∑ j : J, inst.fastSharing * (xp.termCharger j : ℝ)) ∧
  (∑ r : R, ∑ b : B, ω.omegaBar r b ≤
    ∑ i : I, ∑ k : K, inst.betaBound i k * (xp.depotCharger i k : ℝ)) ∧
  (∀ r : R, (((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ), ω.omegaTilde r + ω.omegaHat r) ∈
    convexHull ℝ (inst.convCapExtendedHypograph p r))

@[simp] lemma isApproxOperationalFeasible_iff
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K} {ω : ApproxServiceVars R B} :
    inst.IsApproxOperationalFeasible p xp ω ↔
      ω.Nonneg ∧
      (∀ r : R, (1 / (inst.numIntervals : ℝ)) *
        (∑ t : ZMod inst.numIntervals, (inst.demand p r t : ℝ)) ≤
          (∑ b : B, ω.omegaBar r b) + ω.omegaTilde r + ω.omegaHat r) ∧
      (∀ r : R, ∀ b : B, ω.omegaBar r b ≤ inst.alphaBound r b * (xp.depotBeb r b : ℝ)) ∧
      (∀ r : R, ω.omegaTilde r ≤ (xp.onRouteBeb r : ℝ)) ∧
      (∀ r : R, ω.omegaHat r ≤ (xp.convBus r : ℝ)) ∧
      (∀ r : R, ω.omegaTilde r ≤
        ∑ j ∈ inst.terminalsOf r, inst.fastSharing * (xp.termCharger j : ℝ)) ∧
      (∑ r : R, ω.omegaTilde r ≤ ∑ j : J, inst.fastSharing * (xp.termCharger j : ℝ)) ∧
      (∑ r : R, ∑ b : B, ω.omegaBar r b ≤
        ∑ i : I, ∑ k : K, inst.betaBound i k * (xp.depotCharger i k : ℝ)) ∧
      (∀ r : R, (((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ), ω.omegaTilde r + ω.omegaHat r) ∈
        convexHull ℝ (inst.convCapExtendedHypograph p r)) := Iff.rfl

/-- Optimal value of the approximate operational model. -/
noncomputable def approxOperationalValue
    (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) : EReal :=
  sInf ((fun ω ↦ (∑ r : R, inst.approxRouteCost p r ω : EReal)) ''
    {ω | inst.IsApproxOperationalFeasible p xp ω})

lemma approxOperationalValue_def
    (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.approxOperationalValue p xp =
      sInf ((fun ω ↦ (∑ r : R, inst.approxRouteCost p r ω : EReal)) ''
        {ω | inst.IsApproxOperationalFeasible p xp ω}) := by rfl

private lemma sum_w_eq_sum_z_reordered {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hc : inst.IsOperationalConstraints p xp y) (r : R) (b : B) :
    ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t =
      ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
        ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t := by
  rw [Finset.sum_comm, inst.sum_w_eq_sum_sub_batteryCap_mul_z hc r b]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_sub s.2.le]
  have hsw : ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ k : K, y.z r b i k s t =
      ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals, y.z r b i k s t := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hsw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum ..

/-- Soundness of (10): average demand satisfaction holds for `approxServiceOfVars y`. -/
theorem approx_demand_valid {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) (r : R) :
    (1 / (inst.numIntervals : ℝ)) *
      (∑ t : ZMod inst.numIntervals, (inst.demand p r t : ℝ)) ≤
    (∑ b : B, (inst.approxServiceOfVars y).omegaBar r b) +
      (inst.approxServiceOfVars y).omegaTilde r +
      (inst.approxServiceOfVars y).omegaHat r := by
  obtain ⟨_, hc⟩ := inst.isOperationalLPFeasible_iff.mp hy
  rw [isOperationalConstraints_def] at hc
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hc.2.2.1 r t
  simp only [Finset.sum_add_distrib] at h1
  rw [Finset.sum_comm] at h1
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (inst.numIntervals : ℝ))
  simp only [approxServiceOfVars_omegaBar, approxServiceOfVars_omegaTilde,
    approxServiceOfVars_omegaHat, ← Finset.mul_sum]
  linarith

/-- Soundness of (11a): depot BEB fleet upper bound `\bar{ω}_{rb} ≤ α_{rb} \bar{η}_{rb}`. -/
theorem approx_depotBeb_fleet_valid
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) (r : R) (b : B) :
    (inst.approxServiceOfVars y).omegaBar r b ≤ inst.alphaBound r b * (xp.depotBeb r b : ℝ) := by
  obtain ⟨hnn, hc⟩ := inst.isOperationalLPFeasible_iff.mp hy
  rw [operationalVars_nonneg_iff] at hnn
  have hW := inst.sum_w_eq_sum_z_reordered hc r b
  by_cases hIK : Nonempty (I × K)
  · have hF := inst.depotBeb_cyclic_fleet_sum_le hc r b
    have hv_nonneg : 0 ≤ ∑ s : Fin (inst.batteryCap b + 1),
        ∑ t : ZMod inst.numIntervals, y.v r b s t :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ hnn.2.1 r b s t
    have hstep :
        ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
          ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t ≤
        inst.alphaBound r b *
          ((∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
            ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t) +
           (∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
            (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
      have hden : (0 : ℝ) < ((inst.batteryCap b - s.1 : ℕ) : ℝ) +
          (inst.chargeTime r b i k s : ℝ) := by
        have h1 := Nat.sub_pos_of_lt s.2; have h2 := inst.chargeTime_pos r b i k s; positivity
      have hmul := (div_le_iff₀ hden).mp (inst.le_alphaBound r b i k s)
      nlinarith [hnn.2.2.1 r b i k s t]
    rw [← hW] at hstep
    have hWcomm : ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t =
        ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t := Finset.sum_comm
    rw [hWcomm] at hF
    have hW_le : ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t ≤
        inst.alphaBound r b * ((inst.numIntervals : ℝ) * (xp.depotBeb r b : ℝ)) :=
      hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (inst.alphaBound_nonneg r b))
    rw [approxServiceOfVars_omegaBar]
    have hdiv := mul_le_mul_of_nonneg_left hW_le
      (by positivity : (0 : ℝ) ≤ 1 / (inst.numIntervals : ℝ))
    have hrhs : (1 / (inst.numIntervals : ℝ)) *
        (inst.alphaBound r b * ((inst.numIntervals : ℝ) * (xp.depotBeb r b : ℝ))) =
        inst.alphaBound r b * (xp.depotBeb r b : ℝ) := by
      field_simp [inst.numIntervals_cast_pos.ne']
    linarith
  · have hsum0 : ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
        ∑ t : ZMod inst.numIntervals, ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        by_cases hI : Nonempty I
        · have : IsEmpty K := not_nonempty_iff.mp fun hK ↦ hIK ⟨⟨hI.some, hK.some⟩⟩; simp
        · have : IsEmpty I := not_nonempty_iff.mp hI; simp
    rw [hsum0] at hW
    rw [approxServiceOfVars_omegaBar, hW, mul_zero]
    exact mul_nonneg (inst.alphaBound_nonneg r b) (Nat.cast_nonneg _)

/-- Soundness of (11b)–(11c) and (12a)–(12b): on-route/conventional fleet and terminal capacity
bounds. -/
theorem approx_onRoute_conv_valid {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) :
    (∀ r : R, (inst.approxServiceOfVars y).omegaTilde r ≤ (xp.onRouteBeb r : ℝ)) ∧
    (∀ r : R, (inst.approxServiceOfVars y).omegaHat r ≤ (xp.convBus r : ℝ)) ∧
    (∀ r : R, (inst.approxServiceOfVars y).omegaTilde r ≤
      ∑ j ∈ inst.terminalsOf r, inst.fastSharing * (xp.termCharger j : ℝ)) ∧
    (∑ r : R, (inst.approxServiceOfVars y).omegaTilde r ≤
      ∑ j : J, inst.fastSharing * (xp.termCharger j : ℝ)) := by
  obtain ⟨hnn, hc⟩ := inst.isOperationalLPFeasible_iff.mp hy
  rw [operationalVars_nonneg_iff] at hnn; rw [isOperationalConstraints_def] at hc
  have havg : ∀ (f : ZMod inst.numIntervals → ℝ) (c : ℝ),
      (∀ t, f t ≤ c) → (1 / (inst.numIntervals : ℝ)) * (∑ t, f t) ≤ c := fun f c h ↦ by
    have hsum : ∑ t : ZMod inst.numIntervals, f t ≤ (inst.numIntervals : ℝ) * c :=
      (Finset.sum_le_sum fun t _ ↦ h t).trans (by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul])
    have hmul := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (inst.numIntervals : ℝ))
    have hsimp : (1 / (inst.numIntervals : ℝ)) * ((inst.numIntervals : ℝ) * c) = c := by
      field_simp [inst.numIntervals_cast_pos.ne']
    linarith
  refine ⟨fun r ↦ havg _ _ (hc.2.2.2.2.2.2.2.1 r),
    fun r ↦ havg _ _ (hc.2.2.2.2.2.2.2.2.1 r),
    fun r ↦ havg _ _ fun t ↦ Finset.sum_le_sum fun j hj ↦
      (Finset.single_le_sum (fun r' _ ↦ hnn.2.2.2.1 r' j t)
        ((mem_routesOf_iff inst).mpr hj)).trans (hc.2.1 j t), ?_⟩
  simp only [approxServiceOfVars_omegaTilde]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine havg _ _ fun t ↦ ?_
  have hswap : ∑ r : R, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t =
      ∑ j : J, ∑ r ∈ inst.routesOf j, y.wTilde r j t := by
    have h1 : ∀ r : R, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t =
        ∑ j : J, if j ∈ inst.terminalsOf r then y.wTilde r j t else 0 := fun r ↦ by
      rw [Finset.sum_ite_mem Finset.univ (inst.terminalsOf r), Finset.univ_inter]
    have h2 : ∀ j : J, ∑ r ∈ inst.routesOf j, y.wTilde r j t =
        ∑ r : R, if j ∈ inst.terminalsOf r then y.wTilde r j t else 0 := fun j ↦ by
      rw [routesOf_def, Finset.sum_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hswap]; exact Finset.sum_le_sum fun j _ ↦ hc.2.1 j t

/-- Soundness of (13): depot charging capacity bound on total depot BEB average service. -/
theorem approx_depotCharger_valid
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) :
    ∑ r : R, ∑ b : B, (inst.approxServiceOfVars y).omegaBar r b ≤
      ∑ i : I, ∑ k : K, inst.betaBound i k * (xp.depotCharger i k : ℝ) := by
  by_cases hRB : Nonempty (R × B)
  · obtain ⟨hnn, hc⟩ := inst.isOperationalLPFeasible_iff.mp hy
    rw [operationalVars_nonneg_iff] at hnn
    have hc' := (isOperationalConstraints_def inst p xp y).mp hc
    have hcap : ∀ i k,
        ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
          (inst.chargeTime r b i k s : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t ≤
        (inst.numIntervals : ℝ) * (xp.depotCharger i k : ℝ) := fun i k ↦ by
      have hsum : ∑ t : ZMod inst.numIntervals, ∑ b : B, ∑ r : R,
          ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤
          (inst.numIntervals : ℝ) * (xp.depotCharger i k : ℝ) :=
        (Finset.sum_le_sum fun t _ ↦ hc'.1 i k t).trans (by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul])
      have hrew : (∑ t : ZMod inst.numIntervals, ∑ b : B, ∑ r : R,
          ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
          ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
            (inst.chargeTime r b i k s : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        have hsh : ∀ l ∈ Finset.range (inst.chargeTime r b i k s),
            ∑ t : ZMod inst.numIntervals, y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) =
              ∑ t : ZMod inst.numIntervals, y.z r b i k s t := fun l _ ↦
          Fintype.sum_equiv (Equiv.subRight ((l : ℕ) : ZMod inst.numIntervals)) _ _ (fun _ ↦ rfl)
        rw [Finset.sum_congr rfl hsh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have hcons :
        ∑ r : R, ∑ b : B, ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t =
        ∑ i : I, ∑ k : K, ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
          ((inst.batteryCap b - s.1 : ℕ) : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t := by
      have h1 : ∀ r b, ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t =
          ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
            ((inst.batteryCap b - s.1 : ℕ) : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t :=
        fun r b ↦ by
          rw [inst.sum_w_eq_sum_z_reordered hc r b]
          trans ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
              ((inst.batteryCap b - s.1 : ℕ) : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t
          · exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm (s := (Finset.univ : Finset R))]
      trans ∑ b : B, ∑ i : I, ∑ k : K, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
          ((inst.batteryCap b - s.1 : ℕ) : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have htot :
        ∑ r : R, ∑ b : B, ∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t ≤
        (inst.numIntervals : ℝ) *
          ∑ i : I, ∑ k : K, inst.betaBound i k * (xp.depotCharger i k : ℝ) := by
      rw [hcons, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hinner :
          ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
            ((inst.batteryCap b - s.1 : ℕ) : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t ≤
          inst.betaBound i k *
            ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
              (inst.chargeTime r b i k s : ℝ) * ∑ t : ZMod inst.numIntervals, y.z r b i k s t := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        have hκ : (0 : ℝ) < (inst.chargeTime r b i k s : ℝ) :=
          Nat.cast_pos.mpr (inst.chargeTime_pos r b i k s)
        have hmul := (div_le_iff₀ hκ).mp (inst.le_betaBound i k r b s)
        have hzn : 0 ≤ ∑ t : ZMod inst.numIntervals, y.z r b i k s t :=
          Finset.sum_nonneg fun t _ ↦ hnn.2.2.1 r b i k s t
        nlinarith
      linarith [mul_le_mul_of_nonneg_left (hcap i k) (inst.betaBound_nonneg i k)]
    simp only [approxServiceOfVars_omegaBar, ← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left htot
      (by positivity : (0 : ℝ) ≤ 1 / (inst.numIntervals : ℝ))
    have hsimp : (1 / (inst.numIntervals : ℝ)) * ((inst.numIntervals : ℝ) *
        ∑ i : I, ∑ k : K, inst.betaBound i k * (xp.depotCharger i k : ℝ)) =
        ∑ i : I, ∑ k : K, inst.betaBound i k * (xp.depotCharger i k : ℝ) := by
      field_simp [inst.numIntervals_cast_pos.ne']
    linarith
  · have h0 : ∑ r : R, ∑ b : B, (inst.approxServiceOfVars y).omegaBar r b = 0 := by
      by_cases hR : Nonempty R
      · have : IsEmpty B := not_nonempty_iff.mp fun hB ↦ hRB ⟨⟨hR.some, hB.some⟩⟩; simp
      · have : IsEmpty R := not_nonempty_iff.mp hR; simp
    rw [h0]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (inst.betaBound_nonneg i k) (Nat.cast_nonneg _)

/-- Soundness of (15): `approxRouteCost` lower-bounds `singleRouteCost` for every LP-feasible
schedule `y`. -/
theorem approxRouteCost_le_singleRouteCost
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) (r : R) :
    inst.approxRouteCost p r (inst.approxServiceOfVars y) ≤ inst.singleRouteCost p r y := by
  obtain ⟨hnn, hc⟩ := inst.isOperationalLPFeasible_iff.mp hy
  rw [operationalVars_nonneg_iff] at hnn
  have hTne := inst.numIntervals_cast_pos.ne'
  rw [approxRouteCost_apply, singleRouteCost_eq_sum]
  have hdep : ∑ b : B, inst.approxDepotCost p r b * (inst.approxServiceOfVars y).omegaBar r b ≤
      (∑ b : B, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
        inst.serviceCost p r b s t * y.w r b s t) +
      (∑ b : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
        inst.chargeCost p r b i k s t * y.z r b i k s t) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hIK : Nonempty (I × K)
    · have : Nonempty (ZMod inst.numIntervals × Fin (inst.batteryCap b)) :=
        ⟨(0, ⟨0, inst.batteryCap_pos b⟩)⟩
      have hne2 : (Finset.univ : Finset (ZMod inst.numIntervals × I × K ×
          Fin (inst.batteryCap b))).Nonempty :=
        ⟨(0, hIK.some.1, hIK.some.2, ⟨0, inst.batteryCap_pos b⟩), Finset.mem_univ _⟩
      let mw : ℝ := Finset.univ.inf' Finset.univ_nonempty
        (fun q : ZMod inst.numIntervals × Fin (inst.batteryCap b) ↦ inst.serviceCost p r b q.2 q.1)
      let mz : ℝ := Finset.univ.inf' hne2
        (fun q : ZMod inst.numIntervals × I × K × Fin (inst.batteryCap b) ↦
          inst.chargeCost p r b q.2.1 q.2.2.1 q.2.2.2 q.1 /
            ((inst.batteryCap b - q.2.2.2.1 : ℕ) : ℝ))
      have hcoef : inst.approxDepotCost p r b * (inst.approxServiceOfVars y).omegaBar r b =
          (mw + mz) *
            (∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t) := by
        simp only [approxDepotCost, hne2, ↓reduceDIte, approxServiceOfVars_omegaBar]
        change (inst.numIntervals : ℝ) * (mw + mz) * ((1 / (inst.numIntervals : ℝ)) * _) = _
        field_simp [hTne]
      rw [hcoef, add_mul]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
        have hle : mw ≤ inst.serviceCost p r b s t :=
          Finset.inf'_le (f := fun q : ZMod inst.numIntervals × Fin (inst.batteryCap b) ↦
            inst.serviceCost p r b q.2 q.1) (Finset.mem_univ (t, s))
        exact mul_le_mul_of_nonneg_right hle (hnn.1 r b s t)
      · rw [inst.sum_w_eq_sum_z_reordered hc r b]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (inst.batteryCap b))))]
        have hsw : ∑ i : I, ∑ s : Fin (inst.batteryCap b), ∑ k : K, ∑ t : ZMod inst.numIntervals,
            ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t =
            ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
              ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [hsw, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
        have hle : mz ≤ inst.chargeCost p r b i k s t / ((inst.batteryCap b - s.1 : ℕ) : ℝ) :=
          Finset.inf'_le (f := fun q : ZMod inst.numIntervals × I × K × Fin (inst.batteryCap b) ↦
            inst.chargeCost p r b q.2.1 q.2.2.1 q.2.2.2 q.1 /
              ((inst.batteryCap b - q.2.2.2.1 : ℕ) : ℝ)) (Finset.mem_univ (t, i, k, s))
        have hpos : (0 : ℝ) < ((inst.batteryCap b - s.1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt s.2)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).mp hle) (hnn.2.2.1 r b i k s t)
    · have hW := inst.sum_w_eq_sum_z_reordered hc r b
      have hsum0 : ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
          ∑ t : ZMod inst.numIntervals, ((inst.batteryCap b - s.1 : ℕ) : ℝ) * y.z r b i k s t = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          by_cases hI : Nonempty I
          · have : IsEmpty K := not_nonempty_iff.mp fun hK ↦ hIK ⟨⟨hI.some, hK.some⟩⟩; simp
          · have : IsEmpty I := not_nonempty_iff.mp hI; simp
      rw [hsum0] at hW
      rw [approxServiceOfVars_omegaBar, hW, mul_zero, mul_zero]
      refine add_nonneg
        (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
          mul_nonneg (inst.serviceCost_nonneg p r b s t) (hnn.1 r b s t))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
          Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
            mul_nonneg (inst.chargeCost_nonneg p r b i k s t) (hnn.2.2.1 r b i k s t))
  have hidle : 0 ≤ ∑ b : B, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
      inst.idleCost p r b s t * y.v r b s t :=
    Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (inst.idleCost_nonneg p r b s t) (hnn.2.1 r b s t)
  have honr : inst.approxOnRouteCost p r * (inst.approxServiceOfVars y).omegaTilde r ≤
      ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
        inst.onRouteCost p r j t * y.wTilde r j t := by
    rw [approxOnRouteCost, approxServiceOfVars_omegaTilde]
    split_ifs with hne
    · let mt : ℝ := (Finset.univ ×ˢ inst.terminalsOf r).inf'
        (Finset.Nonempty.product Finset.univ_nonempty hne)
        (fun q : ZMod inst.numIntervals × J ↦ inst.onRouteCost p r q.2 q.1)
      have hcoef : (inst.numIntervals : ℝ) * mt * ((1 / (inst.numIntervals : ℝ)) *
          ∑ t : ZMod inst.numIntervals, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t) =
          mt * ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals, y.wTilde r j t := by
        rw [Finset.sum_comm]; field_simp [hTne]
      change (inst.numIntervals : ℝ) * mt * _ ≤ _
      rw [hcoef, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
      have hmem : (t, j) ∈ Finset.univ ×ˢ inst.terminalsOf r :=
        Finset.mem_product.mpr ⟨Finset.mem_univ t, hj⟩
      have hle : mt ≤ inst.onRouteCost p r j t :=
        Finset.inf'_le (f := fun q : ZMod inst.numIntervals × J ↦ inst.onRouteCost p r q.2 q.1) hmem
      exact mul_le_mul_of_nonneg_right hle (hnn.2.2.2.1 r j t)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have hconv : inst.approxConvCost p r * (inst.approxServiceOfVars y).omegaHat r ≤
      ∑ t : ZMod inst.numIntervals, inst.convCost p r t * y.wHat r t := by
    let mh : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun t : ZMod inst.numIntervals ↦ inst.convCost p r t)
    have hcoef : inst.approxConvCost p r * (inst.approxServiceOfVars y).omegaHat r =
        mh * ∑ t : ZMod inst.numIntervals, y.wHat r t := by
      rw [approxConvCost, approxServiceOfVars_omegaHat]
      change (inst.numIntervals : ℝ) * mh * ((1 / (inst.numIntervals : ℝ)) * _) = _
      field_simp [hTne]
    rw [hcoef, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le (f := fun t' : ZMod inst.numIntervals ↦ inst.convCost p r t')
        (Finset.mem_univ t)) (hnn.2.2.2.2 r t)
  linarith

/-- Trimming excess on-route BEB and conventional service down to demand `d^{pt}_r` preserves LP
feasibility, does not increase route-level or total operational cost, and ensures
`∑_{j ∈ J(r)} wTilde + wHat ≤ d^{pt}_r` at every `(r, t)`. -/
theorem exists_trimmed_operationalLPFeasible {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) :
    ∃ y' : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ,
      inst.IsOperationalLPFeasible p xp y' ∧
      (∀ r t, (∑ j ∈ inst.terminalsOf r, y'.wTilde r j t) + y'.wHat r t ≤
        (inst.demand p r t : ℝ)) ∧
      (∀ r, inst.singleRouteCost p r y' ≤ inst.singleRouteCost p r y) ∧
      inst.operationalCost p y' ≤ inst.operationalCost p y := by
  obtain ⟨hnn, hc⟩ := inst.isOperationalLPFeasible_iff.mp hy
  rw [operationalVars_nonneg_iff] at hnn; rw [isOperationalConstraints_def] at hc
  let S : R → ZMod inst.numIntervals → ℝ :=
    fun r t ↦ (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t
  let lam : R → ZMod inst.numIntervals → ℝ := fun r t ↦
    if (inst.demand p r t : ℝ) < S r t then (inst.demand p r t : ℝ) / S r t else 1
  have hlam0 : ∀ r t, 0 ≤ lam r t := fun r t ↦ by
    dsimp only [lam]; split_ifs with h
    · exact div_nonneg (Nat.cast_nonneg _) (lt_of_le_of_lt (Nat.cast_nonneg _) h).le
    · norm_num
  have hlam1 : ∀ r t, lam r t ≤ 1 := fun r t ↦ by
    dsimp only [lam]; split_ifs with h
    · exact (div_le_one (lt_of_le_of_lt (Nat.cast_nonneg _) h)).mpr h.le
    · exact le_rfl
  let y' : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ :=
    { w := y.w, v := y.v, z := y.z
      wTilde := fun r j t ↦ lam r t * y.wTilde r j t
      wHat := fun r t ↦ lam r t * y.wHat r t }
  have hwt_le : ∀ r j t, y'.wTilde r j t ≤ y.wTilde r j t := fun r j t ↦
    mul_le_of_le_one_left (hnn.2.2.2.1 r j t) (hlam1 r t)
  have hwh_le : ∀ r t, y'.wHat r t ≤ y.wHat r t := fun r t ↦
    mul_le_of_le_one_left (hnn.2.2.2.2 r t) (hlam1 r t)
  have hsum_y' : ∀ r t, (∑ j ∈ inst.terminalsOf r, y'.wTilde r j t) + y'.wHat r t =
      lam r t * S r t := fun r t ↦ by simp only [y', S, ← Finset.mul_sum]; ring
  have htrim : ∀ r t, (∑ j ∈ inst.terminalsOf r, y'.wTilde r j t) + y'.wHat r t ≤
      (inst.demand p r t : ℝ) := fun r t ↦ by
    rw [hsum_y' r t]; dsimp only [lam]; split_ifs with h
    · rw [div_mul_cancel₀ _ (lt_of_le_of_lt (Nat.cast_nonneg _) h).ne']
    · linarith
  have hfeas : inst.IsOperationalLPFeasible p xp y' := by
    rw [isOperationalLPFeasible_iff, operationalVars_nonneg_iff, isOperationalConstraints_def]
    refine ⟨⟨hnn.1, hnn.2.1, hnn.2.2.1,
      fun r j t ↦ mul_nonneg (hlam0 r t) (hnn.2.2.2.1 r j t),
      fun r t ↦ mul_nonneg (hlam0 r t) (hnn.2.2.2.2 r t)⟩,
      hc.1,
      fun j t ↦ (Finset.sum_le_sum fun r _ ↦ hwt_le r j t).trans (hc.2.1 j t),
      fun r t ↦ ?_,
      hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      fun r t ↦ (Finset.sum_le_sum fun j _ ↦ hwt_le r j t).trans (hc.2.2.2.2.2.2.2.1 r t),
      fun r t ↦ (hwh_le r t).trans (hc.2.2.2.2.2.2.2.2.1 r t),
      fun r j hj t ↦ by simp [y', hc.2.2.2.2.2.2.2.2.2 r j hj t]⟩
    rw [add_assoc, hsum_y' r t]; dsimp only [lam]; split_ifs with h
    · rw [div_mul_cancel₀ _ (lt_of_le_of_lt (Nat.cast_nonneg _) h).ne']
      have hw0 : 0 ≤ ∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t :=
        Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun s _ ↦ hnn.1 r b s t
      linarith
    · simpa [S, add_assoc] using hc.2.2.1 r t
  have hrc : ∀ r, inst.singleRouteCost p r y' ≤ inst.singleRouteCost p r y := fun r ↦ by
    rw [singleRouteCost_eq_sum, singleRouteCost_eq_sum]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ inst.terminalsOf r) ↦
      Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hwt_le r j t) (inst.onRouteCost_nonneg p r j t)
    have h2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hwh_le r t) (inst.convCost_nonneg p r t)
    change _ + _ + _ + _ + _ ≤ _ + _ + _ + _ + _; linarith
  have hoc : inst.operationalCost p y' ≤ inst.operationalCost p y := by
    rw [← inst.sum_singleRouteCost_eq_operationalCost p y',
      ← inst.sum_singleRouteCost_eq_operationalCost p y]
    exact Finset.sum_le_sum fun r _ ↦ hrc r
  exact ⟨y', hfeas, htrim, hrc, hoc⟩

/-- Complete soundness of the approximate operational model (10)–(15): every LP-feasible schedule
`y` yields a feasible approximate solution `ω` whose approximate route and total costs lower-bound
those of `y`, and which lies in `conv(hypo(M'_{pr}))` directly on `[0, peakDemand]`. -/
theorem exists_approxOperationalFeasible_of_operationalLPFeasible
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) :
    ∃ ω : ApproxServiceVars R B,
      inst.IsApproxOperationalFeasible p xp ω ∧
      (∀ r : R, xp.onRouteBeb r + xp.convBus r ≤ inst.approxPeakDemand p r →
        (((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ), ω.omegaTilde r + ω.omegaHat r) ∈
          convexHull ℝ (inst.convCapHypograph p r)) ∧
      (∀ r : R, inst.approxRouteCost p r ω ≤ inst.singleRouteCost p r y) ∧
      ∑ r : R, inst.approxRouteCost p r ω ≤ inst.operationalCost p y := by
  obtain ⟨y', hy', htrim, hrc, hoc⟩ := inst.exists_trimmed_operationalLPFeasible hy
  obtain ⟨hnn', hc'⟩ := inst.isOperationalLPFeasible_iff.mp hy'
  let ω := inst.approxServiceOfVars y'
  have honr := inst.approx_onRoute_conv_valid hy'
  have hcap_le : ∀ r : R, ω.omegaTilde r + ω.omegaHat r ≤
      inst.convCapProfile p r (xp.onRouteBeb r + xp.convBus r) := fun r ↦ by
    have hc'' := (isOperationalConstraints_def inst p xp y').mp hc'
    rw [approxServiceOfVars_omegaTilde, approxServiceOfVars_omegaHat, convCapProfile_def,
      ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
    rw [Nat.cast_add]
    exact le_min (htrim r t) (add_le_add (hc''.2.2.2.2.2.2.2.1 r t) (hc''.2.2.2.2.2.2.2.2.1 r t))
  have hfeas : inst.IsApproxOperationalFeasible p xp ω :=
    ⟨inst.approxServiceOfVars_nonneg hnn',
      fun r ↦ inst.approx_demand_valid hy' r,
      fun r b ↦ inst.approx_depotBeb_fleet_valid hy' r b,
      honr.1, honr.2.1, honr.2.2.1, honr.2.2.2,
      inst.approx_depotCharger_valid hy',
      fun r ↦ inst.mem_convexHull_convCapExtendedHypograph_iff.mpr
        ⟨Nat.cast_nonneg _, by rw [convCapReal_natCast]; exact hcap_le r⟩⟩
  have hsum : ∑ r : R, inst.approxRouteCost p r ω ≤ inst.operationalCost p y' := by
    rw [← inst.sum_singleRouteCost_eq_operationalCost p y']
    exact Finset.sum_le_sum fun r _ ↦ inst.approxRouteCost_le_singleRouteCost hy' r
  exact ⟨ω, hfeas, fun r hle ↦ inst.mem_convexHull_convCapHypograph_iff.mpr
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hle, by rw [convCapReal_natCast]; exact hcap_le r⟩,
    fun r ↦ (inst.approxRouteCost_le_singleRouteCost hy' r).trans (hrc r), hsum.trans hoc⟩

/-- The approximate operational model lower-bounds the LP-relaxation operational value. -/
theorem approxOperationalValue_le_operationalLPValue
    (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.approxOperationalValue p xp ≤ inst.operationalLPValue p xp := by
  rw [approxOperationalValue_def, operationalLPValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨ω, hω, _, _, hcost⟩ := inst.exists_approxOperationalFeasible_of_operationalLPFeasible hy
  have hmem : ((∑ r : R, inst.approxRouteCost p r ω : ℝ) : EReal) ∈
      (fun ω ↦ (∑ r : R, inst.approxRouteCost p r ω : EReal)) ''
        {ω | inst.IsApproxOperationalFeasible p xp ω} :=
    ⟨ω, hω, (ereal_coe_sum Finset.univ (fun r ↦ inst.approxRouteCost p r ω)).symm⟩
  exact (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr hcost)

/-- The approximate operational model lower-bounds the integer operational value. -/
theorem approxOperationalValue_le_operationalValue
    (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.approxOperationalValue p xp ≤ inst.operationalValue p xp :=
  (inst.approxOperationalValue_le_operationalLPValue p xp).trans
    (inst.operationalLPValue_le_operationalValue p xp)

end ApproximateModel

end BFEPInstance

end Papers.arxiv_2508_05863
