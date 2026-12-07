module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sezen Ece Kayacık, Beste Basciftci, Albert
   H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas, "Hydrogen Network Expansion Planning
   considering the Chicken-and-egg Dilemma and Market Uncertainty", arXiv:2501.03744 (v2),
   https://arxiv.org/abs/2501.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.MomentDuality.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Distributionally Robust Hydrogen Network Expansion Model and Decision-Dependent Moments

This module formalizes the foundational mathematical model of two-stage distributionally robust
hydrogen network expansion planning under decision-dependent market uncertainty under standard Lean
axioms:

1. **Partitioned network and multi-period horizon**: `NetworkNode`, `supplyNode`, `portNode`,
   `demandNode`, `prevOpen`, and `cumCapacity`.
2. **Program parameters and well-posedness**: `HydrogenExpansionProgram` and `IsWellPosedProgram`.
3. **First-stage investment decisions**: `IsFirstStageFeasible`, `isCompact_firstStageFeasibleSet`,
   `firstStageCost`, and `continuous_firstStageCost`.
4. **Second-stage operational subproblem**: `IsPeriodSubproblemFeasible`, `periodSubproblemObj`,
   `IsSubproblemFeasible`, `subproblemObj`, `exists_isSubproblemFeasible`,
   `exists_isLeast_subproblemObj`, `periodRecourseValue`, `recourseValue`,
   `recourseValue_eq_sum_periodRecourseValue`, and `convexOn_recourseValue_xi`.
5. **Decision-dependent moments**: `boundedLocMoment`, `unboundedLocMoment`,
   `IsCapacityRangeFeasible`, `boundedCapMoment`, `unboundedCapMoment`, and
   `IsCapFirstStageFeasible`.

## Main declarations

- `NetworkNode`, `supplyNode`, `portNode`, `demandNode`, `prevOpen`, `cumCapacity`.
- `HydrogenExpansionProgram`, `IsWellPosedProgram`.
- `IsFirstStageFeasible`, `isCompact_firstStageFeasibleSet`, `firstStageCost`.
- `IsPeriodSubproblemFeasible`, `periodSubproblemObj`, `IsSubproblemFeasible`, `subproblemObj`,
  `exists_isSubproblemFeasible`, `exists_isLeast_subproblemObj`, `periodRecourseValue`,
  `recourseValue`, `recourseValue_eq_sum_periodRecourseValue`, `convexOn_recourseValue_pair`,
  `convexOn_recourseValue_xi`.
- `boundedLocMoment`, `unboundedLocMoment`, `IsCapacityRangeFeasible`, `boundedCapMoment`,
  `unboundedCapMoment`, `IsCapFirstStageFeasible`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 2.1: `(2)` (`IsFirstStageFeasible`, `firstStageCost`), `(3)` (`IsSubproblemFeasible`,
  `subproblemObj`, `recourseValue`).
- Section 2.2, Section 2.3, and Appendix B:
  `(7)` (`boundedLocMoment`), `(10)` (`unboundedLocMoment`), `(8)` (`IsCapacityRangeFeasible`,
  `IsCapFirstStageFeasible`), `(9)` (`boundedCapMoment`), and `(30)` (`unboundedCapMoment`).

## Formalization Notes

See `README.md#formalization-notes` for capacity-range index type `RangeIdx` across `(i, t)`
and minor typographic repairs.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2501_03744

/-! ### 1. Partitioned Network and Multi-Period Horizon -/

/-- Partitioned hydrogen network node type (`Supply ⊕ Port ⊕ Demand`). -/
abbrev NetworkNode (Supply Port Demand : Type*) : Type _ :=
  Supply ⊕ Port ⊕ Demand

/-- Canonical embedding of a supply location into `NetworkNode`. -/
def supplyNode {Supply Port Demand : Type*} : Supply → NetworkNode Supply Port Demand :=
  Sum.inl

/-- Canonical embedding of an import port into `NetworkNode`. -/
def portNode {Supply Port Demand : Type*} : Port → NetworkNode Supply Port Demand :=
  fun i ↦ Sum.inr (Sum.inl i)

/-- Canonical embedding of a demand location into `NetworkNode`. -/
def demandNode {Supply Port Demand : Type*} : Demand → NetworkNode Supply Port Demand :=
  fun j ↦ Sum.inr (Sum.inr j)

lemma supplyNode_def {Supply Port Demand : Type*} (i : Supply) :
    (supplyNode i : NetworkNode Supply Port Demand) = Sum.inl i := by rfl

lemma portNode_def {Supply Port Demand : Type*} (i : Port) :
    (portNode i : NetworkNode Supply Port Demand) = Sum.inr (Sum.inl i) := by rfl

lemma demandNode_def {Supply Port Demand : Type*} (j : Demand) :
    (demandNode j : NetworkNode Supply Port Demand) = Sum.inr (Sum.inr j) := by rfl

theorem supplyNode_injective {Supply Port Demand : Type*} :
    Function.Injective (@supplyNode Supply Port Demand) := Sum.inl_injective

theorem portNode_injective {Supply Port Demand : Type*} :
    Function.Injective (@portNode Supply Port Demand) :=
  Sum.inr_injective.comp Sum.inl_injective

theorem demandNode_injective {Supply Port Demand : Type*} :
    Function.Injective (@demandNode Supply Port Demand) :=
  Sum.inr_injective.comp Sum.inr_injective

@[simp] theorem supplyNode_inj {Supply Port Demand : Type*} {i₁ i₂ : Supply} :
    (supplyNode i₁ : NetworkNode Supply Port Demand) = supplyNode i₂ ↔ i₁ = i₂ :=
  supplyNode_injective.eq_iff

@[simp] theorem portNode_inj {Supply Port Demand : Type*} {i₁ i₂ : Port} :
    (portNode i₁ : NetworkNode Supply Port Demand) = portNode i₂ ↔ i₁ = i₂ :=
  portNode_injective.eq_iff

@[simp] theorem demandNode_inj {Supply Port Demand : Type*} {j₁ j₂ : Demand} :
    (demandNode j₁ : NetworkNode Supply Port Demand) = demandNode j₂ ↔ j₁ = j₂ :=
  demandNode_injective.eq_iff

@[simp] theorem supplyNode_ne_portNode {Supply Port Demand : Type*} (i : Supply) (p : Port) :
    (supplyNode i : NetworkNode Supply Port Demand) ≠ portNode p := Sum.inl_ne_inr

@[simp] theorem portNode_ne_supplyNode {Supply Port Demand : Type*} (p : Port) (i : Supply) :
    (portNode p : NetworkNode Supply Port Demand) ≠ supplyNode i := Sum.inr_ne_inl

@[simp] theorem supplyNode_ne_demandNode {Supply Port Demand : Type*} (i : Supply) (j : Demand) :
    (supplyNode i : NetworkNode Supply Port Demand) ≠ demandNode j := Sum.inl_ne_inr

@[simp] theorem demandNode_ne_supplyNode {Supply Port Demand : Type*} (j : Demand) (i : Supply) :
    (demandNode j : NetworkNode Supply Port Demand) ≠ supplyNode i := Sum.inr_ne_inl

@[simp] theorem portNode_ne_demandNode {Supply Port Demand : Type*} (p : Port) (j : Demand) :
    (portNode p : NetworkNode Supply Port Demand) ≠ demandNode j :=
  fun h ↦ Sum.inl_ne_inr (Sum.inr_injective h)

@[simp] theorem demandNode_ne_portNode {Supply Port Demand : Type*} (j : Demand) (p : Port) :
    (demandNode j : NetworkNode Supply Port Demand) ≠ portNode p :=
  (portNode_ne_demandNode p j).symm

/-- Preceding-period opening state `x i ⟨t - 1, _⟩` for `0 < t.val` and `0` at `t.val = 0`. -/
def prevOpen {Supply : Type*} {T : ℕ} (x : Supply → Fin T → ℝ) (i : Supply) (t : Fin T) : ℝ :=
  if h : 0 < t.val then x i ⟨t.val - 1, by omega⟩ else 0

lemma prevOpen_def {Supply : Type*} {T : ℕ} (x : Supply → Fin T → ℝ) (i : Supply) (t : Fin T) :
    prevOpen x i t = if h : 0 < t.val then x i ⟨t.val - 1, by omega⟩ else 0 := by rfl

@[simp] theorem prevOpen_zero {Supply : Type*} {T : ℕ} (x : Supply → Fin T → ℝ)
    (i : Supply) (t : Fin T) (ht : t.val = 0) : prevOpen x i t = 0 := by simp [prevOpen, ht]

@[simp] theorem prevOpen_zero_fin {Supply : Type*} {T : ℕ} [NeZero T]
    (x : Supply → Fin T → ℝ) (i : Supply) : prevOpen x i 0 = 0 := by simp [prevOpen]

theorem prevOpen_of_pos {Supply : Type*} {T : ℕ} (x : Supply → Fin T → ℝ) (i : Supply)
    (t : Fin T) (ht : 0 < t.val) : prevOpen x i t = x i ⟨t.val - 1, by omega⟩ := by
  simp [prevOpen, ht]

@[simp] theorem prevOpen_zero_fun {Supply : Type*} {T : ℕ} (i : Supply) (t : Fin T) :
    prevOpen (0 : Supply → Fin T → ℝ) i t = 0 := by simp [prevOpen]

theorem continuous_prevOpen {Supply : Type*} {T : ℕ} (i : Supply) (t : Fin T) :
    Continuous (fun x : Supply → Fin T → ℝ ↦ prevOpen x i t) := by
  by_cases ht : 0 < t.val
  · simp only [prevOpen_of_pos _ i t ht]
    exact (continuous_apply (⟨t.val - 1, by omega⟩ : Fin T)).comp (continuous_apply i)
  · simp only [prevOpen_zero _ i t (Nat.eq_zero_of_not_pos ht)]
    exact continuous_const

/-- Cumulative installed capacity at supply node `i` up to period `t`. -/
def cumCapacity {Supply : Type*} {T : ℕ} (y : Supply → Fin T → ℝ) (i : Supply) (t : Fin T) : ℝ :=
  ∑ t' ∈ Finset.univ.filter (· ≤ t), y i t'

lemma cumCapacity_def {Supply : Type*} {T : ℕ} (y : Supply → Fin T → ℝ) (i : Supply)
    (t : Fin T) : cumCapacity y i t = ∑ t' ∈ Finset.univ.filter (· ≤ t), y i t' := by rfl

@[simp] theorem cumCapacity_zero {Supply : Type*} {T : ℕ} (i : Supply) (t : Fin T) :
    cumCapacity (0 : Supply → Fin T → ℝ) i t = 0 := by simp [cumCapacity]

theorem cumCapacity_nonneg {Supply : Type*} {T : ℕ} {y : Supply → Fin T → ℝ} {i : Supply}
    (hy : ∀ t', 0 ≤ y i t') (t : Fin T) : 0 ≤ cumCapacity y i t :=
  Finset.sum_nonneg fun t' _ ↦ hy t'

theorem cumCapacity_add {Supply : Type*} {T : ℕ} (y₁ y₂ : Supply → Fin T → ℝ) (i : Supply)
    (t : Fin T) : cumCapacity (y₁ + y₂) i t = cumCapacity y₁ i t + cumCapacity y₂ i t := by
  simp [cumCapacity, Finset.sum_add_distrib]

theorem cumCapacity_smul {Supply : Type*} {T : ℕ} (c : ℝ) (y : Supply → Fin T → ℝ) (i : Supply)
    (t : Fin T) : cumCapacity (c • y) i t = c * cumCapacity y i t := by
  simp [cumCapacity, Finset.mul_sum]

theorem cumCapacity_mono_y {Supply : Type*} {T : ℕ} {y₁ y₂ : Supply → Fin T → ℝ} {i : Supply}
    (h : ∀ t', y₁ i t' ≤ y₂ i t') (t : Fin T) : cumCapacity y₁ i t ≤ cumCapacity y₂ i t :=
  Finset.sum_le_sum fun t' _ ↦ h t'

theorem abs_cumCapacity_sub_le {Supply : Type*} {T : ℕ} (y₁ y₂ : Supply → Fin T → ℝ)
    (i : Supply) (t : Fin T) :
    |cumCapacity y₁ i t - cumCapacity y₂ i t| ≤ ∑ t' : Fin T, |y₁ i t' - y₂ i t'| := by
  rw [cumCapacity_def, cumCapacity_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)

theorem continuous_cumCapacity {Supply : Type*} {T : ℕ} (i : Supply) (t : Fin T) :
    Continuous (fun y : Supply → Fin T → ℝ ↦ cumCapacity y i t) :=
  continuous_finsetSum _ fun t' _ ↦ (continuous_apply t').comp (continuous_apply i)

/-! ### 2. Program Parameters and Well-Posedness -/

/-- Parameter carrier for a multi-period hydrogen network expansion planning problem. -/
@[ext]
structure HydrogenExpansionProgram (Supply Port Demand : Type*) (T : ℕ) where
  /-- Fixed facility setup cost `c^F_{it}` at supply node `i` and period `t`. -/
  setupCost : Supply → Fin T → ℝ
  /-- Unit variable capacity expansion cost `c^V_{it}` at supply node `i` and period `t`. -/
  varCapCost : Supply → Fin T → ℝ
  /-- Per-period capacity addition ceiling `\overline{C}_{it}` at supply node `i` and period `t`. -/
  capLimit : Supply → Fin T → ℝ
  /-- Unit local hydrogen production cost `c^P_{it}` at supply node `i` and period `t`. -/
  prodCost : Supply → Fin T → ℝ
  /-- Unit hydrogen import cost `c^I_{it}` at port node `i` and period `t`. -/
  importCost : Port → Fin T → ℝ
  /-- Unit hydrogen transportation cost `c^T_{ijt}` between network nodes at period `t`. -/
  transCost : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ
  /-- Unit selling revenue `R_{jt}` per unit of satisfied demand at node `j` and period `t`. -/
  revenue : Demand → Fin T → ℝ
  /-- Support box lower bound `\underline{\xi}_{jt}` at demand node `j` and period `t`. -/
  demandLow : Demand → Fin T → ℝ
  /-- Support box upper bound `\overline{\xi}_{jt}` at demand node `j` and period `t`. -/
  demandHigh : Demand → Fin T → ℝ
  /-- Mean ambiguity half-width `\epsilon_{jt}` at demand node `j` and period `t`. -/
  meanRadius : Demand → Fin T → ℝ

/-- Structural parameter nonnegativity and box-order validity for `HydrogenExpansionProgram`. -/
def IsWellPosedProgram {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : Prop :=
  (∀ i t, 0 ≤ P.capLimit i t) ∧ (∀ j t, 0 ≤ P.demandLow j t) ∧
    (∀ j t, P.demandLow j t ≤ P.demandHigh j t) ∧ (∀ j t, 0 ≤ P.meanRadius j t)

lemma isWellPosedProgram_def {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    IsWellPosedProgram P = ((∀ i t, 0 ≤ P.capLimit i t) ∧ (∀ j t, 0 ≤ P.demandLow j t) ∧
      (∀ j t, P.demandLow j t ≤ P.demandHigh j t) ∧ (∀ j t, 0 ≤ P.meanRadius j t)) := by rfl

@[simp, grind =]
lemma isWellPosedProgram_iff {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} :
    IsWellPosedProgram P ↔ (∀ i t, 0 ≤ P.capLimit i t) ∧ (∀ j t, 0 ≤ P.demandLow j t) ∧
      (∀ j t, P.demandLow j t ≤ P.demandHigh j t) ∧ (∀ j t, 0 ≤ P.meanRadius j t) := .rfl

theorem IsWellPosedProgram.capLimit_nonneg {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (h : IsWellPosedProgram P)
    (i : Supply) (t : Fin T) : 0 ≤ P.capLimit i t := h.1 i t

theorem IsWellPosedProgram.demandLow_nonneg {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (h : IsWellPosedProgram P)
    (j : Demand) (t : Fin T) : 0 ≤ P.demandLow j t := h.2.1 j t

theorem IsWellPosedProgram.demandLow_le_demandHigh {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (h : IsWellPosedProgram P)
    (j : Demand) (t : Fin T) : P.demandLow j t ≤ P.demandHigh j t := h.2.2.1 j t

theorem IsWellPosedProgram.meanRadius_nonneg {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (h : IsWellPosedProgram P)
    (j : Demand) (t : Fin T) : 0 ≤ P.meanRadius j t := h.2.2.2 j t

/-! ### 3. First-Stage Investment Decisions and Objective -/

/-- First-stage feasibility for opening trajectory `x` and capacity additions `y`. -/
def IsFirstStageFeasible {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (x y : Supply → Fin T → ℝ) : Prop :=
  (∀ i t, y i t ≤ P.capLimit i t * x i t) ∧
    (∀ i (t : Fin T), 0 < t.val → prevOpen x i t ≤ x i t) ∧
    (∀ i t, Optimization.IsBinary (x i t)) ∧ (∀ i t, 0 ≤ y i t)

lemma isFirstStageFeasible_def {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (x y : Supply → Fin T → ℝ) :
    IsFirstStageFeasible P x y =
      ((∀ i t, y i t ≤ P.capLimit i t * x i t) ∧
        (∀ i (t : Fin T), 0 < t.val → prevOpen x i t ≤ x i t) ∧
        (∀ i t, Optimization.IsBinary (x i t)) ∧ (∀ i t, 0 ≤ y i t)) := by rfl

@[simp, grind =]
lemma isFirstStageFeasible_iff {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ} :
    IsFirstStageFeasible P x y ↔
      (∀ i t, y i t ≤ P.capLimit i t * x i t) ∧
        (∀ i (t : Fin T), 0 < t.val → prevOpen x i t ≤ x i t) ∧
        (∀ i t, Optimization.IsBinary (x i t)) ∧ (∀ i t, 0 ≤ y i t) := .rfl

theorem IsFirstStageFeasible.y_le_capLimit_mul_x {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) (t : Fin T) :
    y i t ≤ P.capLimit i t * x i t := h.1 i t

theorem IsFirstStageFeasible.prevOpen_le_x {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) {t : Fin T} (ht : 0 < t.val) :
    prevOpen x i t ≤ x i t := h.2.1 i t ht

theorem IsFirstStageFeasible.x_isBinary {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) (t : Fin T) :
    Optimization.IsBinary (x i t) := h.2.2.1 i t

theorem IsFirstStageFeasible.y_nonneg {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) (t : Fin T) : 0 ≤ y i t := h.2.2.2 i t

theorem isFirstStageFeasible_zero {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : IsFirstStageFeasible P 0 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ le_rfl⟩

theorem IsFirstStageFeasible.x_nonneg {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) (t : Fin T) : 0 ≤ x i t :=
  (h.x_isBinary i t).nonneg

theorem IsFirstStageFeasible.x_le_one {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) (t : Fin T) : x i t ≤ 1 :=
  (h.x_isBinary i t).le_one

theorem IsFirstStageFeasible.y_le_capLimit {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (hcap : ∀ i t, 0 ≤ P.capLimit i t)
    (i : Supply) (t : Fin T) : y i t ≤ P.capLimit i t :=
  (h.y_le_capLimit_mul_x i t).trans (mul_le_of_le_one_right (hcap i t) (h.x_le_one i t))

/-- Irreversibility of facility opening across periods. -/
theorem IsFirstStageFeasible.x_mono {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {x y : Supply → Fin T → ℝ}
    (h : IsFirstStageFeasible P x y) (i : Supply) {t₁ t₂ : Fin T} (ht : t₁ ≤ t₂) :
    x i t₁ ≤ x i t₂ := by
  have hstep : ∀ k (t : Fin T), t₁ ≤ t → t.val - t₁.val = k → x i t₁ ≤ x i t := by
    intro k
    induction k with
    | zero => intro t hle hdiff; have heq : t₁ = t := Fin.ext (by omega); rw [heq]
    | succ k ih =>
      intro t hle hdiff
      have ht_pos : 0 < t.val := by omega
      let t' : Fin T := ⟨t.val - 1, by omega⟩
      have h1 : x i t₁ ≤ x i t' :=
        ih t' (by change t₁.val ≤ t.val - 1; omega) (by dsimp [t']; omega)
      have h2 : x i t' ≤ x i t := by
        simpa [t', prevOpen_of_pos x i t ht_pos] using h.prevOpen_le_x i ht_pos
      exact h1.trans h2
  exact hstep (t₂.val - t₁.val) t₂ ht rfl

/-- Compactness of the first-stage feasible region in the product topology. -/
theorem isCompact_firstStageFeasibleSet {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    IsCompact {p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) |
      IsFirstStageFeasible P p.1 p.2} := by
  let fx (i : Supply) (t : Fin T) (p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ)) : ℝ :=
    p.1 i t
  let fy (i : Supply) (t : Fin T) (p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ)) : ℝ :=
    p.2 i t
  have cfx (i : Supply) (t : Fin T) : Continuous (fx i t) :=
    ((continuous_apply t (ι := Fin T) (A := fun _ ↦ ℝ)).comp
      (continuous_apply i (ι := Supply) (A := fun _ ↦ Fin T → ℝ))).comp continuous_fst
  have cfy (i : Supply) (t : Fin T) : Continuous (fy i t) :=
    ((continuous_apply t (ι := Fin T) (A := fun _ ↦ ℝ)).comp
      (continuous_apply i (ι := Supply) (A := fun _ ↦ Fin T → ℝ))).comp continuous_snd
  have h1 : IsClosed {p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) |
      ∀ i t, p.2 i t ≤ P.capLimit i t * p.1 i t} := by
    convert isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_le (cfy i t)
      ((continuous_const (y := P.capLimit i t)).mul (cfx i t)) using 1
    ext p; simp [fx, fy]
  let S2 (i : Supply) (t : Fin T) : Set ((Supply → Fin T → ℝ) × (Supply → Fin T → ℝ)) :=
    {p | 0 < t.val → prevOpen p.1 i t ≤ p.1 i t}
  have hS2 (i : Supply) (t : Fin T) : IsClosed (S2 i t) := by
    by_cases ht : 0 < t.val
    · have heq : S2 i t = {p | prevOpen p.1 i t ≤ fx i t p} := by ext p; simp [S2, ht, fx]
      rw [heq]; exact isClosed_le ((continuous_prevOpen i t).comp continuous_fst) (cfx i t)
    · have heq : S2 i t = Set.univ := by ext p; simp [S2, ht]
      rw [heq]; exact isClosed_univ
  have h2 : IsClosed {p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) |
      ∀ i (t : Fin T), 0 < t.val → prevOpen p.1 i t ≤ p.1 i t} := by
    convert isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ hS2 i t using 1
    ext p; simp [S2]
  have h3 : IsClosed {p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) |
      ∀ i t, Optimization.IsBinary (p.1 i t)} := by
    convert isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
      (isClosed_eq (cfx i t) (continuous_const (y := (0 : ℝ)))).union
        (isClosed_eq (cfx i t) (continuous_const (y := (1 : ℝ)))) using 1
    ext p; simp [Optimization.isBinary_iff, fx]
  have h4 : IsClosed {p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) | ∀ i t, 0 ≤ p.2 i t} := by
    convert isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
      isClosed_le (continuous_const (y := (0 : ℝ))) (cfy i t) using 1
    ext p; simp [fy]
  have hclosed : IsClosed {p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) |
      IsFirstStageFeasible P p.1 p.2} := by
    convert (h1.inter h2).inter (h3.inter h4) using 1
    ext p; simp [IsFirstStageFeasible, and_assoc]
  refine ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ))
    (b := 1)).prod (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun t ↦
      isCompact_Icc (a := (0 : ℝ)) (b := max 0 (P.capLimit i t)))).of_isClosed_subset hclosed ?_
  rintro ⟨x, y⟩ hfeas
  refine ⟨fun i _ t _ ↦ ⟨hfeas.x_nonneg i t, hfeas.x_le_one i t⟩,
    fun i _ t _ ↦ ⟨hfeas.y_nonneg i t, ?_⟩⟩
  rcases hfeas.x_isBinary i t with hx0 | hx1
  · have hy0 : y i t ≤ 0 := by
      have hb := hfeas.y_le_capLimit_mul_x i t
      rw [hx0, mul_zero] at hb
      exact hb
    exact hy0.trans (le_max_left _ _)
  · have hyc : y i t ≤ P.capLimit i t := by
      have hb := hfeas.y_le_capLimit_mul_x i t
      rw [hx1, mul_one] at hb
      exact hb
    exact hyc.trans (le_max_right _ _)

/-- First-stage total set-up and capacity investment cost. -/
def firstStageCost {Supply Port Demand : Type*} [Fintype Supply] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (x y : Supply → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : Supply,
    (P.setupCost i t * (x i t - prevOpen x i t) + P.varCapCost i t * y i t)

lemma firstStageCost_def {Supply Port Demand : Type*} [Fintype Supply] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (x y : Supply → Fin T → ℝ) :
    firstStageCost P x y = ∑ t : Fin T, ∑ i : Supply,
      (P.setupCost i t * (x i t - prevOpen x i t) + P.varCapCost i t * y i t) := by rfl

@[simp] theorem firstStageCost_zero {Supply Port Demand : Type*} [Fintype Supply] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    firstStageCost P 0 0 = 0 := by simp [firstStageCost_def P]

theorem continuous_firstStageCost {Supply Port Demand : Type*} [Fintype Supply] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    Continuous (fun p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) ↦
      firstStageCost P p.1 p.2) := by
  simp_rw [firstStageCost_def P]
  refine continuous_finsetSum _ fun t _ ↦ continuous_finsetSum _ fun i _ ↦ ?_
  have hx : Continuous (fun p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) ↦ p.1 i t) :=
    ((continuous_apply t (ι := Fin T) (A := fun _ ↦ ℝ)).comp
      (continuous_apply i (ι := Supply) (A := fun _ ↦ Fin T → ℝ))).comp continuous_fst
  have hp : Continuous (fun p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) ↦
      prevOpen p.1 i t) := (continuous_prevOpen i t).comp continuous_fst
  have hy : Continuous (fun p : (Supply → Fin T → ℝ) × (Supply → Fin T → ℝ) ↦ p.2 i t) :=
    ((continuous_apply t (ι := Fin T) (A := fun _ ↦ ℝ)).comp
      (continuous_apply i (ι := Supply) (A := fun _ ↦ Fin T → ℝ))).comp continuous_snd
  exact (continuous_const.mul (hx.sub hp)).add (continuous_const.mul hy)

/-! ### 4. Second-Stage Operational Subproblem and Recourse Value -/

/-- Single-period operational flow tuple `(ht, zt, vt)`. -/
abbrev PeriodFlowTuple (Supply Port Demand : Type*) : Type _ :=
  (Supply → ℝ) ×
    (NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ) × (Port → ℝ)

/-- Full-horizon operational flow tuple `(h, z, v)`. -/
abbrev SubproblemFlowTuple (Supply Port Demand : Type*) (T : ℕ) : Type _ :=
  (Supply → Fin T → ℝ) ×
    (NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ) ×
    (Port → Fin T → ℝ)

/-- Feasibility of single-period operational decisions `(ht, zt, vt)` at period `t`. -/
def IsPeriodSubproblemFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ) (ht : Supply → ℝ)
    (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) : Prop :=
  (∀ i, ht i ≤ cumCapacity y i t) ∧
    (∀ i, ht i = ∑ j : Demand, zt (supplyNode i) (demandNode j)) ∧
    (∀ i, vt i = ∑ j : Demand, zt (portNode i) (demandNode j)) ∧
    (∀ j, (∑ i : Supply, zt (supplyNode i) (demandNode j)) +
      (∑ i : Port, zt (portNode i) (demandNode j)) = ξt j) ∧
    (∀ i, 0 ≤ ht i) ∧ (∀ u w, 0 ≤ zt u w) ∧ (∀ i, 0 ≤ vt i)

lemma isPeriodSubproblemFeasible_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ) (ht : Supply → ℝ)
    (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) :
    IsPeriodSubproblemFeasible y t ξt ht zt vt =
      ((∀ i, ht i ≤ cumCapacity y i t) ∧
        (∀ i, ht i = ∑ j : Demand, zt (supplyNode i) (demandNode j)) ∧
        (∀ i, vt i = ∑ j : Demand, zt (portNode i) (demandNode j)) ∧
        (∀ j, (∑ i : Supply, zt (supplyNode i) (demandNode j)) +
          (∑ i : Port, zt (portNode i) (demandNode j)) = ξt j) ∧
        (∀ i, 0 ≤ ht i) ∧ (∀ u w, 0 ≤ zt u w) ∧ (∀ i, 0 ≤ vt i)) := by rfl

@[simp, grind =]
lemma isPeriodSubproblemFeasible_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {y : Supply → Fin T → ℝ} {t : Fin T} {ξt : Demand → ℝ} {ht : Supply → ℝ}
    {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} :
    IsPeriodSubproblemFeasible y t ξt ht zt vt ↔
      (∀ i, ht i ≤ cumCapacity y i t) ∧
        (∀ i, ht i = ∑ j : Demand, zt (supplyNode i) (demandNode j)) ∧
        (∀ i, vt i = ∑ j : Demand, zt (portNode i) (demandNode j)) ∧
        (∀ j, (∑ i : Supply, zt (supplyNode i) (demandNode j)) +
          (∑ i : Port, zt (portNode i) (demandNode j)) = ξt j) ∧
        (∀ i, 0 ≤ ht i) ∧ (∀ u w, 0 ≤ zt u w) ∧ (∀ i, 0 ≤ vt i) := .rfl

/-- Single-period net operational cost at period `t`. -/
def periodSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    (ξt : Demand → ℝ) (ht : Supply → ℝ)
    (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) : ℝ :=
  (∑ i : Supply, P.prodCost i t * ht i) + (∑ i : Port, P.importCost i t * vt i) +
    ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
        zt (supplyNode i) (demandNode j)) +
      (∑ i : Port, P.transCost (portNode i) (demandNode j) t *
        zt (portNode i) (demandNode j))) - P.revenue j t * ξt j)

lemma periodSubproblemObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    (ξt : Demand → ℝ) (ht : Supply → ℝ)
    (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
    (vt : Port → ℝ) :
    periodSubproblemObj P t ξt ht zt vt =
      (∑ i : Supply, P.prodCost i t * ht i) + (∑ i : Port, P.importCost i t * vt i) +
        ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
            zt (supplyNode i) (demandNode j)) +
          (∑ i : Port, P.transCost (portNode i) (demandNode j) t *
            zt (portNode i) (demandNode j))) - P.revenue j t * ξt j) := by rfl

/-- Full-horizon operational feasibility of `(h, z, v)` given `y` and `ξ`. -/
def IsSubproblemFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) : Prop :=
  (∀ i t, h i t ≤ cumCapacity y i t) ∧
    (∀ i t, h i t = ∑ j : Demand, z (supplyNode i) (demandNode j) t) ∧
    (∀ i t, v i t = ∑ j : Demand, z (portNode i) (demandNode j) t) ∧
    (∀ j t, (∑ i : Supply, z (supplyNode i) (demandNode j) t) +
      (∑ i : Port, z (portNode i) (demandNode j) t) = ξ j t) ∧
    (∀ i t, 0 ≤ h i t) ∧ (∀ u w t, 0 ≤ z u w t) ∧ (∀ i t, 0 ≤ v i t)

lemma isSubproblemFeasible_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) :
    IsSubproblemFeasible y ξ h z v =
      ((∀ i t, h i t ≤ cumCapacity y i t) ∧
        (∀ i t, h i t = ∑ j : Demand, z (supplyNode i) (demandNode j) t) ∧
        (∀ i t, v i t = ∑ j : Demand, z (portNode i) (demandNode j) t) ∧
        (∀ j t, (∑ i : Supply, z (supplyNode i) (demandNode j) t) +
          (∑ i : Port, z (portNode i) (demandNode j) t) = ξ j t) ∧
        (∀ i t, 0 ≤ h i t) ∧ (∀ u w t, 0 ≤ z u w t) ∧ (∀ i t, 0 ≤ v i t)) := by rfl

@[simp, grind =]
lemma isSubproblemFeasible_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {y : Supply → Fin T → ℝ} {ξ : Demand → Fin T → ℝ} {h : Supply → Fin T → ℝ}
    {z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Port → Fin T → ℝ} :
    IsSubproblemFeasible y ξ h z v ↔
      (∀ i t, h i t ≤ cumCapacity y i t) ∧
        (∀ i t, h i t = ∑ j : Demand, z (supplyNode i) (demandNode j) t) ∧
        (∀ i t, v i t = ∑ j : Demand, z (portNode i) (demandNode j) t) ∧
        (∀ j t, (∑ i : Supply, z (supplyNode i) (demandNode j) t) +
          (∑ i : Port, z (portNode i) (demandNode j) t) = ξ j t) ∧
        (∀ i t, 0 ≤ h i t) ∧ (∀ u w t, 0 ≤ z u w t) ∧ (∀ i t, 0 ≤ v i t) := .rfl

/-- Full-horizon second-stage net operational objective. -/
def subproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ξ : Demand → Fin T → ℝ) (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, periodSubproblemObj P t
    (fun j ↦ ξ j t) (fun i ↦ h i t) (fun u w ↦ z u w t) (fun i ↦ v i t)

lemma subproblemObj_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ξ : Demand → Fin T → ℝ) (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) :
    subproblemObj P ξ h z v =
      ∑ t : Fin T,
        ((∑ i : Supply, P.prodCost i t * h i t) + (∑ i : Port, P.importCost i t * v i t) +
          ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
              z (supplyNode i) (demandNode j) t) +
            (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
              z (portNode p) (demandNode j) t)) - P.revenue j t * ξ j t)) := by rfl

theorem isSubproblemFeasible_iff_forall_period {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {y : Supply → Fin T → ℝ} {ξ : Demand → Fin T → ℝ} {h : Supply → Fin T → ℝ}
    {z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Port → Fin T → ℝ} :
    IsSubproblemFeasible y ξ h z v ↔
      ∀ t : Fin T, IsPeriodSubproblemFeasible y t
        (fun j ↦ ξ j t) (fun i ↦ h i t) (fun u w ↦ z u w t) (fun i ↦ v i t) := by
  simp only [isSubproblemFeasible_iff, isPeriodSubproblemFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ t ↦
      ⟨fun i ↦ h1 i t, fun i ↦ h2 i t, fun i ↦ h3 i t, fun j ↦ h4 j t,
        fun i ↦ h5 i t, fun u w ↦ h6 u w t, fun i ↦ h7 i t⟩,
    fun hall ↦ ⟨fun i t ↦ (hall t).1 i, fun i t ↦ (hall t).2.1 i, fun i t ↦ (hall t).2.2.1 i,
      fun j t ↦ (hall t).2.2.2.1 j, fun i t ↦ (hall t).2.2.2.2.1 i,
      fun u w t ↦ (hall t).2.2.2.2.2.1 u w, fun i t ↦ (hall t).2.2.2.2.2.2 i⟩⟩

theorem subproblemObj_eq_sum_periodSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (ξ : Demand → Fin T → ℝ) (h : Supply → Fin T → ℝ)
    (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
    (v : Port → Fin T → ℝ) :
    subproblemObj P ξ h z v = ∑ t : Fin T, periodSubproblemObj P t
      (fun j ↦ ξ j t) (fun i ↦ h i t) (fun u w ↦ z u w t) (fun i ↦ v i t) := by rfl

/-- Single-period relatively complete recourse via port imports. -/
theorem exists_isPeriodSubproblemFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t') (t : Fin T)
    {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) :
    ∃ (ht : Supply → ℝ)
      (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ)
      (vt : Port → ℝ), IsPeriodSubproblemFeasible y t ξt ht zt vt := by
  classical
  let p₀ : Port := Classical.arbitrary Port
  let zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ :=
    fun u w ↦ match u, w with
      | Sum.inr (Sum.inl p), Sum.inr (Sum.inr j) => if p = p₀ then ξt j else 0
      | _, _ => 0
  let vt : Port → ℝ := fun p ↦ if p = p₀ then ∑ j : Demand, ξt j else 0
  refine ⟨0, zt, vt, fun i ↦ cumCapacity_nonneg (hy i) t,
    fun i ↦ by simp [zt, supplyNode, demandNode],
    fun p ↦ by simp only [vt, zt, portNode, demandNode]; split_ifs <;> simp,
    fun j ↦ by simp [zt, supplyNode, portNode, demandNode], fun _ ↦ le_rfl, fun u w ↦ ?_,
    fun p ↦ ?_⟩
  · rcases u with i | (p | d₁) <;> rcases w with i' | (p' | j)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ if p = p₀ then ξt j else 0
      split_ifs
      · exact hξ j
      · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  · simp only [vt]
    split_ifs
    · exact Finset.sum_nonneg fun j _ ↦ hξ j
    · exact le_rfl

/-- Full-horizon relatively complete recourse. -/
theorem exists_isSubproblemFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) :
    ∃ (h : Supply → Fin T → ℝ)
      (z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ)
      (v : Port → Fin T → ℝ), IsSubproblemFeasible y ξ h z v := by
  have hex : ∀ t : Fin T, ∃ q : PeriodFlowTuple Supply Port Demand,
      IsPeriodSubproblemFeasible y t (fun j ↦ ξ j t) q.1 q.2.1 q.2.2 := fun t ↦ by
    obtain ⟨ht, zt, vt, hf⟩ :=
      exists_isPeriodSubproblemFeasible (Port := Port) hy t (fun j ↦ hξ j t)
    exact ⟨(ht, zt, vt), hf⟩
  choose q hq using hex
  exact ⟨fun i t ↦ (q t).1 i, fun u w t ↦ (q t).2.1 u w, fun p t ↦ (q t).2.2 p,
    isSubproblemFeasible_iff_forall_period.mpr hq⟩

private def canonicalPeriodFlow {Supply Port Demand : Type*}
    (zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ) :
    NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ
  | Sum.inl i, Sum.inr (Sum.inr j) => zt (supplyNode i) (demandNode j)
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr j) => zt (portNode p) (demandNode j)
  | _, _ => 0

private lemma isPeriodSubproblemFeasible_canonical {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {y : Supply → Fin T → ℝ} {t : Fin T} {ξt : Demand → ℝ} {ht : Supply → ℝ}
    {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} (hf : IsPeriodSubproblemFeasible y t ξt ht zt vt) :
    IsPeriodSubproblemFeasible y t ξt ht (canonicalPeriodFlow zt) vt := by
  rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, fun u w ↦ ?_, h7⟩
  rcases u with i | (p | d₁) <;> rcases w with i' | (p' | j)
  · exact le_rfl
  · exact le_rfl
  · exact h6 (supplyNode i) (demandNode j)
  · exact le_rfl
  · exact le_rfl
  · exact h6 (portNode p) (demandNode j)
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

private lemma canonical_period_bounds {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {y : Supply → Fin T → ℝ} {t : Fin T} {ξt : Demand → ℝ} {ht : Supply → ℝ}
    {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} (hf : IsPeriodSubproblemFeasible y t ξt ht zt vt) :
    let M : ℝ := ∑ j : Demand, ξt j
    (∀ i, ht i ∈ Set.Icc 0 M) ∧ (∀ u w, canonicalPeriodFlow zt u w ∈ Set.Icc 0 M) ∧
      (∀ p, vt p ∈ Set.Icc 0 M) := by
  rcases hf with ⟨_, h2, h3, h4, h5, h6, h7⟩
  have hξ_nn : ∀ j, 0 ≤ ξt j := fun j ↦ by
    rw [← h4 j]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ h6 _ _) (Finset.sum_nonneg fun _ _ ↦ h6 _ _)
  have hzS_le : ∀ i j, zt (supplyNode i) (demandNode j) ≤ ξt j := fun i j ↦ by
    rw [← h4 j]
    have h1 := Finset.single_le_sum (fun i' _ ↦ h6 (supplyNode i') (demandNode j))
      (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ p : Port, zt (portNode p) (demandNode j) := Finset.sum_nonneg fun _ _ ↦ h6 _ _
    linarith
  have hzP_le : ∀ p j, zt (portNode p) (demandNode j) ≤ ξt j := fun p j ↦ by
    rw [← h4 j]
    have h1 : 0 ≤ ∑ i : Supply, zt (supplyNode i) (demandNode j) :=
      Finset.sum_nonneg fun _ _ ↦ h6 _ _
    have h2 := Finset.single_le_sum (fun p' _ ↦ h6 (portNode p') (demandNode j)) (Finset.mem_univ p)
    linarith
  have hM_nn : 0 ≤ ∑ j : Demand, ξt j := Finset.sum_nonneg fun j _ ↦ hξ_nn j
  have hξ_M : ∀ j, ξt j ≤ ∑ j' : Demand, ξt j' := fun j ↦
    Finset.single_le_sum (fun j' _ ↦ hξ_nn j') (Finset.mem_univ j)
  refine ⟨fun i ↦ ⟨h5 i, (h2 i).symm ▸ Finset.sum_le_sum fun j _ ↦ hzS_le i j⟩, fun u w ↦ ?_,
    fun p ↦ ⟨h7 p, (h3 p).symm ▸ Finset.sum_le_sum fun j _ ↦ hzP_le p j⟩⟩
  rcases u with i | (p | d₁) <;> rcases w with i' | (p' | j)
  · exact ⟨le_rfl, hM_nn⟩
  · exact ⟨le_rfl, hM_nn⟩
  · exact ⟨h6 _ _, (hzS_le i j).trans (hξ_M j)⟩
  · exact ⟨le_rfl, hM_nn⟩
  · exact ⟨le_rfl, hM_nn⟩
  · exact ⟨h6 _ _, (hzP_le p j).trans (hξ_M j)⟩
  · exact ⟨le_rfl, hM_nn⟩
  · exact ⟨le_rfl, hM_nn⟩
  · exact ⟨le_rfl, hM_nn⟩

private lemma neg_abs_mul_le_of_mem_Icc {c x M : ℝ} (hx : x ∈ Set.Icc 0 M) :
    -|c| * M ≤ c * x := by
  have h1 : -|c| * M ≤ -|c| * x := by linarith [mul_le_mul_of_nonneg_left hx.2 (abs_nonneg c)]
  exact h1.trans (mul_le_mul_of_nonneg_right (neg_abs_le c) hx.1)

theorem bddBelow_periodSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (t : Fin T) (ξt : Demand → ℝ) :
    BddBelow ((fun q : PeriodFlowTuple Supply Port Demand ↦
      periodSubproblemObj P t ξt q.1 q.2.1 q.2.2) ''
      {q | IsPeriodSubproblemFeasible y t ξt q.1 q.2.1 q.2.2}) := by
  let M : ℝ := ∑ j : Demand, ξt j
  refine ⟨(∑ i : Supply, -|P.prodCost i t| * M) + (∑ p : Port, -|P.importCost p t| * M) +
    ∑ j : Demand, (((∑ i : Supply, -|P.transCost (supplyNode i) (demandNode j) t| * M) +
      (∑ p : Port, -|P.transCost (portNode p) (demandNode j) t| * M)) -
      |P.revenue j t| * |ξt j|), ?_⟩
  rintro _ ⟨⟨ht, zt, vt⟩, hf, rfl⟩
  obtain ⟨hbH, hbZ, hbV⟩ := canonical_period_bounds hf
  change _ ≤ periodSubproblemObj P t ξt ht (canonicalPeriodFlow zt) vt
  rw [periodSubproblemObj_def]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ ↦ neg_abs_mul_le_of_mem_Icc (hbH i))
    (Finset.sum_le_sum fun p _ ↦ neg_abs_mul_le_of_mem_Icc (hbV p)))
    (Finset.sum_le_sum fun j _ ↦ sub_le_sub (add_le_add
      (Finset.sum_le_sum fun i _ ↦ neg_abs_mul_le_of_mem_Icc (hbZ _ _))
      (Finset.sum_le_sum fun p _ ↦ neg_abs_mul_le_of_mem_Icc (hbZ _ _)))
      (by rw [← abs_mul]; exact le_abs_self _))

theorem bddBelow_subproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) :
    BddBelow ((fun q : SubproblemFlowTuple Supply Port Demand T ↦
      subproblemObj P ξ q.1 q.2.1 q.2.2) '' {q | IsSubproblemFeasible y ξ q.1 q.2.1 q.2.2}) := by
  choose b hb using fun t : Fin T ↦ bddBelow_periodSubproblemObj P y t (fun j ↦ ξ j t)
  refine ⟨∑ t : Fin T, b t, ?_⟩
  rintro _ ⟨⟨h, z, v⟩, hf, rfl⟩
  change _ ≤ subproblemObj P ξ h z v
  rw [subproblemObj_eq_sum_periodSubproblemObj]
  refine Finset.sum_le_sum fun t _ ↦ hb t ?_
  exact ⟨(fun i ↦ h i t, fun u w ↦ z u w t, fun p ↦ v p t),
    isSubproblemFeasible_iff_forall_period.mp hf t, rfl⟩

/-- Single-period minimum attainment on the bounded flow box. -/
theorem exists_isLeast_periodSubproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t') (t : Fin T)
    {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) :
    ∃ ht zt vt, IsPeriodSubproblemFeasible y t ξt ht zt vt ∧
      IsLeast ((fun q : PeriodFlowTuple Supply Port Demand ↦
        periodSubproblemObj P t ξt q.1 q.2.1 q.2.2) ''
        {q | IsPeriodSubproblemFeasible y t ξt q.1 q.2.1 q.2.2})
        (periodSubproblemObj P t ξt ht zt vt) := by
  let fH (i : Supply) (q : PeriodFlowTuple Supply Port Demand) : ℝ := q.1 i
  let fZ (u w : NetworkNode Supply Port Demand) (q : PeriodFlowTuple Supply Port Demand) : ℝ :=
    q.2.1 u w
  let fV (p : Port) (q : PeriodFlowTuple Supply Port Demand) : ℝ := q.2.2 p
  have cH (i : Supply) : Continuous (fH i) := (continuous_apply i).comp continuous_fst
  have cZ (u w : NetworkNode Supply Port Demand) : Continuous (fZ u w) :=
    ((continuous_apply w (ι := NetworkNode Supply Port Demand) (A := fun _ ↦ ℝ)).comp
      (continuous_apply u (ι := NetworkNode Supply Port Demand) (A := fun _ ↦
        NetworkNode Supply Port Demand → ℝ))).comp (continuous_fst.comp continuous_snd)
  have cV (p : Port) : Continuous (fV p) :=
    (continuous_apply p).comp (continuous_snd.comp continuous_snd)
  have hobj_cont : Continuous (fun q : PeriodFlowTuple Supply Port Demand ↦
      periodSubproblemObj P t ξt q.1 q.2.1 q.2.2) :=
    ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul (cH i)).add
      (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (cV p))).add
      (continuous_finsetSum _ fun j _ ↦ ((continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (cZ (supplyNode i) (demandNode j))).add
        (continuous_finsetSum _ fun p _ ↦
          continuous_const.mul (cZ (portNode p) (demandNode j)))).sub continuous_const)
  have hfeas_closed : IsClosed {q : PeriodFlowTuple Supply Port Demand |
      IsPeriodSubproblemFeasible y t ξt q.1 q.2.1 q.2.2} := by
    have s1 := isClosed_iInter fun i ↦
      isClosed_le (cH i) (continuous_const (y := cumCapacity y i t))
    have s2 := isClosed_iInter fun i ↦ isClosed_eq (cH i)
      (continuous_finsetSum (Finset.univ : Finset Demand)
        fun j _ ↦ cZ (supplyNode i) (demandNode j))
    have s3 := isClosed_iInter fun p ↦ isClosed_eq (cV p)
      (continuous_finsetSum (Finset.univ : Finset Demand)
        fun j _ ↦ cZ (portNode p) (demandNode j))
    have s4 := isClosed_iInter fun j ↦ isClosed_eq
      ((continuous_finsetSum (Finset.univ : Finset Supply)
          fun i _ ↦ cZ (supplyNode i) (demandNode j)).add
        (continuous_finsetSum (Finset.univ : Finset Port)
          fun p _ ↦ cZ (portNode p) (demandNode j)))
      (continuous_const (y := ξt j))
    have s5 := isClosed_iInter fun i ↦ isClosed_le (continuous_const (y := (0 : ℝ))) (cH i)
    have s6 := isClosed_iInter fun u ↦ isClosed_iInter fun w ↦
      isClosed_le (continuous_const (y := (0 : ℝ))) (cZ u w)
    have s7 := isClosed_iInter fun p ↦ isClosed_le (continuous_const (y := (0 : ℝ))) (cV p)
    convert ((s1.inter s2).inter (s3.inter s4)).inter (s5.inter (s6.inter s7)) using 1
    ext q; simp [IsPeriodSubproblemFeasible, and_assoc, fH, fZ, fV]
  let M : ℝ := ∑ j : Demand, ξt j
  let Box : Set (PeriodFlowTuple Supply Port Demand) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) M) ×ˢ
      ((Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) M))
  have hBox : IsCompact Box := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let K : Set (PeriodFlowTuple Supply Port Demand) :=
    {q | IsPeriodSubproblemFeasible y t ξt q.1 q.2.1 q.2.2} ∩ Box
  have hK_comp : IsCompact K :=
    hBox.of_isClosed_subset (hfeas_closed.inter hBox.isClosed) Set.inter_subset_right
  obtain ⟨ht₀, zt₀, vt₀, hf₀⟩ := exists_isPeriodSubproblemFeasible (Port := Port) hy t hξ
  obtain ⟨hbH, hbZ, hbV⟩ := canonical_period_bounds hf₀
  have hf₀_can : IsPeriodSubproblemFeasible y t ξt ht₀ (canonicalPeriodFlow zt₀) vt₀ :=
    isPeriodSubproblemFeasible_canonical hf₀
  have hmem₀ : (ht₀, canonicalPeriodFlow zt₀, vt₀) ∈ K :=
    ⟨hf₀_can, fun i _ ↦ hbH i, fun u _ w _ ↦ hbZ u w, fun p _ ↦ hbV p⟩
  obtain ⟨⟨ht, zt, vt⟩, hmemK, hmin⟩ := hK_comp.exists_isMinOn ⟨_, hmem₀⟩ hobj_cont.continuousOn
  refine ⟨ht, zt, vt, hmemK.1, ⟨⟨(ht, zt, vt), hmemK.1, rfl⟩, ?_⟩⟩
  rintro _ ⟨⟨h', z', v'⟩, hf', rfl⟩
  obtain ⟨hbH', hbZ', hbV'⟩ := canonical_period_bounds hf'
  have hf'_can : IsPeriodSubproblemFeasible y t ξt h' (canonicalPeriodFlow z') v' :=
    isPeriodSubproblemFeasible_canonical hf'
  have hmem' : (h', canonicalPeriodFlow z', v') ∈ K :=
    ⟨hf'_can, fun i _ ↦ hbH' i, fun u _ w _ ↦ hbZ' u w, fun p _ ↦ hbV' p⟩
  exact isMinOn_iff.mp hmin (h', canonicalPeriodFlow z', v') hmem'

/-- Full-horizon operational minimum attainment. -/
theorem exists_isLeast_subproblemObj {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) :
    ∃ h z v, IsSubproblemFeasible y ξ h z v ∧
      IsLeast ((fun q : SubproblemFlowTuple Supply Port Demand T ↦
        subproblemObj P ξ q.1 q.2.1 q.2.2) '' {q | IsSubproblemFeasible y ξ q.1 q.2.1 q.2.2})
        (subproblemObj P ξ h z v) := by
  choose q hq using fun t : Fin T ↦ show ∃ q : PeriodFlowTuple Supply Port Demand,
      IsPeriodSubproblemFeasible y t (fun j ↦ ξ j t) q.1 q.2.1 q.2.2 ∧
        IsLeast ((fun q' : PeriodFlowTuple Supply Port Demand ↦
          periodSubproblemObj P t (fun j ↦ ξ j t) q'.1 q'.2.1 q'.2.2) ''
          {q' | IsPeriodSubproblemFeasible y t (fun j ↦ ξ j t) q'.1 q'.2.1 q'.2.2})
          (periodSubproblemObj P t (fun j ↦ ξ j t) q.1 q.2.1 q.2.2) by
    obtain ⟨ht, zt, vt, hf, hL⟩ := exists_isLeast_periodSubproblemObj P hy t (fun j ↦ hξ j t)
    exact ⟨(ht, zt, vt), hf, hL⟩
  let h : Supply → Fin T → ℝ := fun i t ↦ (q t).1 i
  let z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ :=
    fun u w t ↦ (q t).2.1 u w
  let v : Port → Fin T → ℝ := fun p t ↦ (q t).2.2 p
  have hf : IsSubproblemFeasible y ξ h z v :=
    isSubproblemFeasible_iff_forall_period.mpr fun t ↦ (hq t).1
  refine ⟨h, z, v, hf, ⟨⟨(h, z, v), hf, rfl⟩, ?_⟩⟩
  rintro _ ⟨⟨h', z', v'⟩, hf', rfl⟩
  change subproblemObj P ξ h z v ≤ subproblemObj P ξ h' z' v'
  rw [subproblemObj_eq_sum_periodSubproblemObj, subproblemObj_eq_sum_periodSubproblemObj]
  refine Finset.sum_le_sum fun t _ ↦ (hq t).2.2 ?_
  exact ⟨(fun i ↦ h' i t, fun u w ↦ z' u w t, fun p ↦ v' p t),
    isSubproblemFeasible_iff_forall_period.mp hf' t, rfl⟩

/-- Optimal single-period second-stage recourse value at period `t`. -/
noncomputable def periodRecourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξt : Demand → ℝ) (t : Fin T) : ℝ :=
  sInf ((fun q : PeriodFlowTuple Supply Port Demand ↦
    periodSubproblemObj P t ξt q.1 q.2.1 q.2.2) ''
    {q | IsPeriodSubproblemFeasible y t ξt q.1 q.2.1 q.2.2})

/-- Optimal full-horizon second-stage recourse value `f(x, y, ξ)`. -/
noncomputable def recourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) : ℝ :=
  sInf ((fun q : SubproblemFlowTuple Supply Port Demand T ↦
    subproblemObj P ξ q.1 q.2.1 q.2.2) '' {q | IsSubproblemFeasible y ξ q.1 q.2.1 q.2.2})

lemma periodRecourseValue_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξt : Demand → ℝ) (t : Fin T) :
    periodRecourseValue P y ξt t =
      sInf ((fun q : PeriodFlowTuple Supply Port Demand ↦
        periodSubproblemObj P t ξt q.1 q.2.1 q.2.2) ''
        {q | IsPeriodSubproblemFeasible y t ξt q.1 q.2.1 q.2.2}) := by rfl

lemma recourseValue_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (y : Supply → Fin T → ℝ) (ξ : Demand → Fin T → ℝ) :
    recourseValue P y ξ =
      sInf ((fun q : SubproblemFlowTuple Supply Port Demand T ↦
        subproblemObj P ξ q.1 q.2.1 q.2.2) ''
        {q | IsSubproblemFeasible y ξ q.1 q.2.1 q.2.2}) := by rfl

theorem periodRecourseValue_le_of_feasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) {y : Supply → Fin T → ℝ} {t : Fin T}
    {ξt : Demand → ℝ} {ht : Supply → ℝ}
    {zt : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ}
    {vt : Port → ℝ} (hf : IsPeriodSubproblemFeasible y t ξt ht zt vt) :
    periodRecourseValue P y ξt t ≤ periodSubproblemObj P t ξt ht zt vt :=
  csInf_le (bddBelow_periodSubproblemObj P y t ξt) ⟨(ht, zt, vt), hf, rfl⟩

theorem recourseValue_le_of_feasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) {y : Supply → Fin T → ℝ}
    {ξ : Demand → Fin T → ℝ} {h : Supply → Fin T → ℝ}
    {z : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → Fin T → ℝ}
    {v : Port → Fin T → ℝ} (hf : IsSubproblemFeasible y ξ h z v) :
    recourseValue P y ξ ≤ subproblemObj P ξ h z v :=
  csInf_le (bddBelow_subproblemObj P y ξ) ⟨(h, z, v), hf, rfl⟩

theorem exists_feasible_periodRecourseValue_eq {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t') (t : Fin T)
    {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) :
    ∃ ht zt vt, IsPeriodSubproblemFeasible y t ξt ht zt vt ∧
      periodSubproblemObj P t ξt ht zt vt = periodRecourseValue P y ξt t := by
  obtain ⟨ht, zt, vt, hf, hL⟩ := exists_isLeast_periodSubproblemObj P hy t hξ
  exact ⟨ht, zt, vt, hf, hL.csInf_eq.symm⟩

theorem exists_feasible_recourseValue_eq {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) :
    ∃ h z v, IsSubproblemFeasible y ξ h z v ∧
      subproblemObj P ξ h z v = recourseValue P y ξ := by
  obtain ⟨h, z, v, hf, hL⟩ := exists_isLeast_subproblemObj P hy hξ
  exact ⟨h, z, v, hf, hL.csInf_eq.symm⟩

theorem isLeast_subproblemObj_recourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) :
    IsLeast ((fun q : SubproblemFlowTuple Supply Port Demand T ↦
      subproblemObj P ξ q.1 q.2.1 q.2.2) '' {q | IsSubproblemFeasible y ξ q.1 q.2.1 q.2.2})
      (recourseValue P y ξ) := by
  obtain ⟨_, _, _, _, hL⟩ := exists_isLeast_subproblemObj P hy hξ
  rwa [hL.csInf_eq.symm] at hL

theorem le_recourseValue_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) {c : ℝ} :
    c ≤ recourseValue P y ξ ↔
      ∀ h z v, IsSubproblemFeasible y ξ h z v → c ≤ subproblemObj P ξ h z v := by
  obtain ⟨h₀, z₀, v₀, hf₀⟩ := exists_isSubproblemFeasible (Port := Port) hy hξ
  have hne : ((fun q : SubproblemFlowTuple Supply Port Demand T ↦
      subproblemObj P ξ q.1 q.2.1 q.2.2) ''
      {q | IsSubproblemFeasible y ξ q.1 q.2.1 q.2.2}).Nonempty :=
    ⟨_, ⟨(h₀, z₀, v₀), hf₀, rfl⟩⟩
  rw [recourseValue_def, le_csInf_iff (bddBelow_subproblemObj P y ξ) hne]
  exact ⟨fun H h z v hf ↦ H _ ⟨(h, z, v), hf, rfl⟩,
    fun H _ ⟨⟨h, z, v⟩, hf, heq⟩ ↦ heq ▸ H h z v hf⟩

theorem recourseValue_le_iff_exists_feasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) {α : ℝ} :
    recourseValue P y ξ ≤ α ↔
      ∃ h z v, IsSubproblemFeasible y ξ h z v ∧ subproblemObj P ξ h z v ≤ α := by
  refine ⟨fun hle ↦ ?_, fun ⟨h, z, v, hf, hle⟩ ↦ (recourseValue_le_of_feasible P hf).trans hle⟩
  obtain ⟨h, z, v, hf, heq⟩ := exists_feasible_recourseValue_eq P hy hξ
  exact ⟨h, z, v, hf, heq.le.trans hle⟩

/-- Period-wise additive separability of `recourseValue`. -/
theorem recourseValue_eq_sum_periodRecourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {ξ : Demand → Fin T → ℝ} (hξ : ∀ j t, 0 ≤ ξ j t) :
    recourseValue P y ξ = ∑ t : Fin T, periodRecourseValue P y (fun j ↦ ξ j t) t := by
  refine le_antisymm ?_ ?_
  · have hex : ∀ t : Fin T, ∃ q : PeriodFlowTuple Supply Port Demand,
        IsPeriodSubproblemFeasible y t (fun j ↦ ξ j t) q.1 q.2.1 q.2.2 ∧
          periodSubproblemObj P t (fun j ↦ ξ j t) q.1 q.2.1 q.2.2 =
            periodRecourseValue P y (fun j ↦ ξ j t) t := fun t ↦ by
      obtain ⟨ht, zt, vt, hf, heq⟩ := exists_feasible_periodRecourseValue_eq P hy t (fun j ↦ hξ j t)
      exact ⟨(ht, zt, vt), hf, heq⟩
    choose q hq using hex
    have hf : IsSubproblemFeasible y ξ (fun i t ↦ (q t).1 i)
        (fun u w t ↦ (q t).2.1 u w) (fun p t ↦ (q t).2.2 p) :=
      isSubproblemFeasible_iff_forall_period.mpr fun t ↦ (hq t).1
    refine (recourseValue_le_of_feasible P hf).trans_eq ?_
    exact Finset.sum_congr rfl fun t _ ↦ (hq t).2
  · obtain ⟨h, z, v, hf, heq⟩ := exists_feasible_recourseValue_eq P hy hξ
    rw [← heq, subproblemObj_eq_sum_periodSubproblemObj]
    exact Finset.sum_le_sum fun t _ ↦
      periodRecourseValue_le_of_feasible P (isSubproblemFeasible_iff_forall_period.mp hf t)

theorem convex_nonnegDemandSet {Demand : Type*} {T : ℕ} :
    Convex ℝ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
  fun _ h₁ _ h₂ _ _ ha hb _ j t ↦ add_nonneg (mul_nonneg ha (h₁ j t)) (mul_nonneg hb (h₂ j t))

/-- Joint convexity of `(y, ξ) ↦ recourseValue P y ξ` on the nonnegative orthant. -/
theorem convexOn_recourseValue_pair {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    ConvexOn ℝ {p : (Supply → Fin T → ℝ) × (Demand → Fin T → ℝ) |
      (∀ i t, 0 ≤ p.1 i t) ∧ (∀ j t, 0 ≤ p.2 j t)} (fun p ↦ recourseValue P p.1 p.2) := by
  refine ⟨fun ⟨y₁, ξ₁⟩ ⟨hy₁, hξ₁⟩ ⟨y₂, ξ₂⟩ ⟨hy₂, hξ₂⟩ a b ha hb _ ↦
      ⟨fun i t ↦ add_nonneg (mul_nonneg ha (hy₁ i t)) (mul_nonneg hb (hy₂ i t)),
        fun j t ↦ add_nonneg (mul_nonneg ha (hξ₁ j t)) (mul_nonneg hb (hξ₂ j t))⟩, ?_⟩
  rintro ⟨y₁, ξ₁⟩ ⟨hy₁, hξ₁⟩ ⟨y₂, ξ₂⟩ ⟨hy₂, hξ₂⟩ a b ha hb _
  dsimp only
  obtain ⟨h₁, z₁, v₁, ⟨c1₁, c2₁, c3₁, c4₁, c5₁, c6₁, c7₁⟩, heq₁⟩ :=
    exists_feasible_recourseValue_eq P hy₁ hξ₁
  obtain ⟨h₂, z₂, v₂, ⟨c1₂, c2₂, c3₂, c4₂, c5₂, c6₂, c7₂⟩, heq₂⟩ :=
    exists_feasible_recourseValue_eq P hy₂ hξ₂
  have hf : IsSubproblemFeasible (a • y₁ + b • y₂) (a • ξ₁ + b • ξ₂)
      (a • h₁ + b • h₂) (a • z₁ + b • z₂) (a • v₁ + b • v₂) := by
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun p t ↦ ?_, fun j t ↦ ?_,
      fun i t ↦ add_nonneg (mul_nonneg ha (c5₁ i t)) (mul_nonneg hb (c5₂ i t)),
      fun u w t ↦ add_nonneg (mul_nonneg ha (c6₁ u w t)) (mul_nonneg hb (c6₂ u w t)),
      fun p t ↦ add_nonneg (mul_nonneg ha (c7₁ p t)) (mul_nonneg hb (c7₂ p t))⟩
    · rw [cumCapacity_add, cumCapacity_smul, cumCapacity_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (c1₁ i t) ha)
        (mul_le_mul_of_nonneg_left (c1₂ i t) hb)
    · simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, c2₁ i t, c2₂ i t]
    · simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, c3₁ p t, c3₂ p t]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := c4₁ j t
      have h2 := c4₂ j t
      dsimp only at h1 h2
      rw [← h1, ← h2]
      ring
  refine (recourseValue_le_of_feasible P hf).trans_eq ?_
  rw [← heq₁, ← heq₂, subproblemObj_eq_sum_periodSubproblemObj,
    subproblemObj_eq_sum_periodSubproblemObj, subproblemObj_eq_sum_periodSubproblemObj,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [periodSubproblemObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hS : ∑ i : Supply, P.prodCost i t * (a * h₁ i t + b * h₂ i t) =
      a * ∑ i : Supply, P.prodCost i t * h₁ i t + b * ∑ i : Supply, P.prodCost i t * h₂ i t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP : ∑ p : Port, P.importCost p t * (a * v₁ p t + b * v₂ p t) =
      a * ∑ p : Port, P.importCost p t * v₁ p t + b * ∑ p : Port, P.importCost p t * v₂ p t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hD : ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
        (a * z₁ (supplyNode i) (demandNode j) t + b * z₂ (supplyNode i) (demandNode j) t)) +
      (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
        (a * z₁ (portNode p) (demandNode j) t + b * z₂ (portNode p) (demandNode j) t))) -
      P.revenue j t * (a * ξ₁ j t + b * ξ₂ j t)) =
      a * ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z₁ (supplyNode i) (demandNode j) t) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z₁ (portNode p) (demandNode j) t)) - P.revenue j t * ξ₁ j t) +
      b * ∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z₂ (supplyNode i) (demandNode j) t) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z₂ (portNode p) (demandNode j) t)) - P.revenue j t * ξ₂ j t) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : ∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          (a * z₁ (supplyNode i) (demandNode j) t + b * z₂ (supplyNode i) (demandNode j) t) =
        ∑ i : Supply, (a * (P.transCost (supplyNode i) (demandNode j) t *
            z₁ (supplyNode i) (demandNode j) t) +
          b * (P.transCost (supplyNode i) (demandNode j) t *
            z₂ (supplyNode i) (demandNode j) t)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hp : ∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          (a * z₁ (portNode p) (demandNode j) t + b * z₂ (portNode p) (demandNode j) t) =
        ∑ p : Port, (a * (P.transCost (portNode p) (demandNode j) t *
            z₁ (portNode p) (demandNode j) t) +
          b * (P.transCost (portNode p) (demandNode j) t *
            z₂ (portNode p) (demandNode j) t)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit : (∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
            (a * z₁ (supplyNode i) (demandNode j) t + b * z₂ (supplyNode i) (demandNode j) t)) +
          (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            (a * z₁ (portNode p) (demandNode j) t + b * z₂ (portNode p) (demandNode j) t)) -
          P.revenue j t * (a * ξ₁ j t + b * ξ₂ j t) =
        (∑ i : Supply, (a * (P.transCost (supplyNode i) (demandNode j) t *
            z₁ (supplyNode i) (demandNode j) t) +
          b * (P.transCost (supplyNode i) (demandNode j) t *
            z₂ (supplyNode i) (demandNode j) t))) +
          (∑ p : Port, (a * (P.transCost (portNode p) (demandNode j) t *
            z₁ (portNode p) (demandNode j) t) +
          b * (P.transCost (portNode p) (demandNode j) t *
            z₂ (portNode p) (demandNode j) t))) -
          P.revenue j t * (a * ξ₁ j t + b * ξ₂ j t) := by rw [hs, hp]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hS, hP, hD]
  ring

/-- Convexity of `ξ ↦ recourseValue P y ξ` on the nonnegative demand orthant for `y ≥ 0`. -/
theorem convexOn_recourseValue_xi {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) {y : Supply → Fin T → ℝ}
    (hy : ∀ i t, 0 ≤ y i t) :
    ConvexOn ℝ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} (recourseValue P y) := by
  refine ⟨convex_nonnegDemandSet, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
  have hpair := (convexOn_recourseValue_pair P).2 (x := (y, ξ₁)) ⟨hy, hξ₁⟩
    (y := (y, ξ₂)) ⟨hy, hξ₂⟩ ha hb hab
  have hy_eq : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
  simpa [Prod.smul_mk, Prod.mk_add_mk, hy_eq] using hpair

/-! ### 5. Decision-Dependent Location-Based and Capacity-Based Moment Functions -/

/-- Bounded location-based piecewise-linear mean demand function. -/
def boundedLocMoment {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) : ℝ :=
  min (barMu j t * (1 + ∑ i : Supply, lamL i j * x i t)) (barMu j t * (1 + barB j t))

lemma boundedLocMoment_def {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) :
    boundedLocMoment barMu lamL barB x j t =
      min (barMu j t * (1 + ∑ i : Supply, lamL i j * x i t)) (barMu j t * (1 + barB j t)) := by rfl

@[simp] lemma boundedLocMoment_apply {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) :
    boundedLocMoment barMu lamL barB x j t =
      min (barMu j t * (1 + ∑ i : Supply, lamL i j * x i t)) (barMu j t * (1 + barB j t)) := by rfl

/-- Unbounded location-based affine mean demand function. -/
def unboundedLocMoment {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) : ℝ :=
  barMu j t * (1 + ∑ i : Supply, lamL i j * x i t)

lemma unboundedLocMoment_def {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) :
    unboundedLocMoment barMu lamL x j t =
      barMu j t * (1 + ∑ i : Supply, lamL i j * x i t) := by rfl

@[simp] lemma unboundedLocMoment_apply {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) :
    unboundedLocMoment barMu lamL x j t =
      barMu j t * (1 + ∑ i : Supply, lamL i j * x i t) := by rfl

theorem boundedLocMoment_le_unboundedLocMoment {Supply Demand : Type*} [Fintype Supply] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamL : Supply → Demand → ℝ) (barB : Demand → Fin T → ℝ)
    (x : Supply → Fin T → ℝ) (j : Demand) (t : Fin T) :
    boundedLocMoment barMu lamL barB x j t ≤ unboundedLocMoment barMu lamL x j t := min_le_left _ _

/-- Big-$M$ capacity-range indicator feasibility predicate. -/
def IsCapacityRangeFeasible {Supply RangeIdx : Type*} [Fintype RangeIdx] {T : ℕ}
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) : Prop :=
  (∀ i t r, l i t r - M * (1 - e i t r) ≤ cumCapacity y i t ∧
      cumCapacity y i t ≤ u i t r + M * (1 - e i t r)) ∧
    (∀ i t, ∑ r : RangeIdx, e i t r = 1) ∧ (∀ i t r, Optimization.IsBinary (e i t r))

lemma isCapacityRangeFeasible_def {Supply RangeIdx : Type*} [Fintype RangeIdx] {T : ℕ}
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    IsCapacityRangeFeasible l u M y e =
      ((∀ i t r, l i t r - M * (1 - e i t r) ≤ cumCapacity y i t ∧
          cumCapacity y i t ≤ u i t r + M * (1 - e i t r)) ∧
        (∀ i t, ∑ r : RangeIdx, e i t r = 1) ∧ (∀ i t r, Optimization.IsBinary (e i t r))) := by rfl

@[simp, grind =]
lemma isCapacityRangeFeasible_iff {Supply RangeIdx : Type*} [Fintype RangeIdx] {T : ℕ}
    {l u : Supply → Fin T → RangeIdx → ℝ} {M : ℝ}
    {y : Supply → Fin T → ℝ} {e : Supply → Fin T → RangeIdx → ℝ} :
    IsCapacityRangeFeasible l u M y e ↔
      (∀ i t r, l i t r - M * (1 - e i t r) ≤ cumCapacity y i t ∧
          cumCapacity y i t ≤ u i t r + M * (1 - e i t r)) ∧
        (∀ i t, ∑ r : RangeIdx, e i t r = 1) ∧ (∀ i t r, Optimization.IsBinary (e i t r)) := .rfl

theorem IsCapacityRangeFeasible.mem_Icc_of_eq_one {Supply RangeIdx : Type*}
    [Fintype RangeIdx] {T : ℕ} {l u : Supply → Fin T → RangeIdx → ℝ} {M : ℝ}
    {y : Supply → Fin T → ℝ} {e : Supply → Fin T → RangeIdx → ℝ}
    (h : IsCapacityRangeFeasible l u M y e) {i : Supply} {t : Fin T} {r : RangeIdx}
    (he : e i t r = 1) : cumCapacity y i t ∈ Set.Icc (l i t r) (u i t r) := by
  obtain ⟨hb1, hb2⟩ := h.1 i t r
  exact ⟨by simpa [he] using hb1, by simpa [he] using hb2⟩

theorem IsCapacityRangeFeasible.existsUnique_eq_one {Supply RangeIdx : Type*}
    [Fintype RangeIdx] {T : ℕ} {l u : Supply → Fin T → RangeIdx → ℝ} {M : ℝ}
    {y : Supply → Fin T → ℝ} {e : Supply → Fin T → RangeIdx → ℝ}
    (h : IsCapacityRangeFeasible l u M y e) (i : Supply) (t : Fin T) :
    ∃! r : RangeIdx, e i t r = 1 := by
  have hex : ∃ r : RangeIdx, e i t r = 1 := by
    by_contra hnone; push Not at hnone
    have hz : ∀ r : RangeIdx, e i t r = 0 := fun r ↦ (h.2.2 i t r).eq_zero_of_ne_one (hnone r)
    have hsum := h.2.1 i t; simp [hz] at hsum
  obtain ⟨r₀, hr₀⟩ := hex
  refine ⟨r₀, hr₀, fun r₁ hr₁ ↦ ?_⟩
  by_contra hne
  have hle : e i t r₁ + e i t r₀ ≤ ∑ r : RangeIdx, e i t r := by
    classical
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun r _ _ ↦ (h.2.2 i t r).nonneg
  linarith [h.2.1 i t]

/-- Bounded capacity-based piecewise-linear mean demand function. -/
def boundedCapMoment {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (barB : Demand → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ)
    (j : Demand) (t : Fin T) : ℝ :=
  min (barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r))
    (barMu j t * (1 + barB j t))

lemma boundedCapMoment_def {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (barB : Demand → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ)
    (j : Demand) (t : Fin T) :
    boundedCapMoment barMu lamC barB e j t =
      min (barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r))
        (barMu j t * (1 + barB j t)) := by rfl

@[simp] lemma boundedCapMoment_apply {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (barB : Demand → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ)
    (j : Demand) (t : Fin T) :
    boundedCapMoment barMu lamC barB e j t =
      min (barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r))
        (barMu j t * (1 + barB j t)) := by rfl

/-- Unbounded capacity-based affine mean demand function. -/
def unboundedCapMoment {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (e : Supply → Fin T → RangeIdx → ℝ) (j : Demand) (t : Fin T) : ℝ :=
  barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r)

lemma unboundedCapMoment_def {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (e : Supply → Fin T → RangeIdx → ℝ) (j : Demand) (t : Fin T) :
    unboundedCapMoment barMu lamC e j t =
      barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r) := by rfl

@[simp] lemma unboundedCapMoment_apply {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (e : Supply → Fin T → RangeIdx → ℝ) (j : Demand) (t : Fin T) :
    unboundedCapMoment barMu lamC e j t =
      barMu j t * (1 + ∑ i : Supply, ∑ r : RangeIdx, lamC i j r * e i t r) := by rfl

theorem boundedCapMoment_le_unboundedCapMoment {Supply Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype RangeIdx] {T : ℕ}
    (barMu : Demand → Fin T → ℝ) (lamC : Supply → Demand → RangeIdx → ℝ)
    (barB : Demand → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ)
    (j : Demand) (t : Fin T) :
    boundedCapMoment barMu lamC barB e j t ≤ unboundedCapMoment barMu lamC e j t := min_le_left _ _

/-- Combined first-stage and capacity-range feasibility predicate. -/
def IsCapFirstStageFeasible {Supply Port Demand RangeIdx : Type*} [Fintype RangeIdx] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧ IsCapacityRangeFeasible l u M y e

lemma isCapFirstStageFeasible_def {Supply Port Demand RangeIdx : Type*}
    [Fintype RangeIdx] {T : ℕ} (P : HydrogenExpansionProgram Supply Port Demand T)
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    IsCapFirstStageFeasible P l u M x y e =
      (IsFirstStageFeasible P x y ∧ IsCapacityRangeFeasible l u M y e) := by rfl

@[simp, grind =]
lemma isCapFirstStageFeasible_iff {Supply Port Demand RangeIdx : Type*}
    [Fintype RangeIdx] {T : ℕ} {P : HydrogenExpansionProgram Supply Port Demand T}
    {l u : Supply → Fin T → RangeIdx → ℝ} {M : ℝ}
    {x y : Supply → Fin T → ℝ} {e : Supply → Fin T → RangeIdx → ℝ} :
    IsCapFirstStageFeasible P l u M x y e ↔
      IsFirstStageFeasible P x y ∧ IsCapacityRangeFeasible l u M y e := .rfl

end Papers.arxiv_2501_03744
