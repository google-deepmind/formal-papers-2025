module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dongwei Zhao, Stefanos Delikaraoglou, Vladimir Dvorkin, Alberto J. Lamadrid L., and Audun
   Botterud, "Optimizing Bidding Curves for Renewable Energy in Two-Settlement Electricity
   Markets", arXiv:2501.18732 (v2), https://arxiv.org/abs/2501.18732, DOI:
   10.1109/PMAPS70385.2026.11762301. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_18732.MarketClearing

import Mathlib.Tactic.Linarith

/-!
# Bilevel Optimization Formulations for VRE Bidding Curves (`arXiv:2501.18732v2`, Sections 3--5)

Formalizes the bilevel optimization models for day-ahead variable renewable energy (VRE) bidding
curves in two-settlement electricity markets from Sections 3--5 of Zhao, Delikaraoglou, Dvorkin,
Lamadrid L., and Botterud (`arXiv:2501.18732v2`):

1. **General bilevel bidding curve optimization (`BiD`, Section 3)**: joint optimization over
multi-segment VRE bidding curves
   `(C^W, W)`, lower-level day-ahead market-clearing dispatches `\Phi^{DA}`, and scenario-indexed
   real-time re-dispatches `\Phi_\omega^{RT}` (`IsBiDFeasible`, `bidCostSet`, `bidOptVal`,
   `IsBiDOptimal`).
2. **Quantity-only zero-price single-segment model (`BiD-q`, Section 4)**: single-segment
zero-price VRE quantity optimization
   (`IsBiDQFeasible`, `bidQCostSet`, `bidQOptVal`, `IsBiDQOptimal`).
3. **Fixed-price and zero-segment-constrained variants (Section 4 `\label{rem}` and Section 5
   `\label{section:givenprice}`)**: bilevel optimization with given nonnegative bidding prices
   (`IsFixedPriceBiDFeasible`, `fixedPriceBidCostSet`, `fixedPriceBidOptVal`,
   `IsFixedPriceBiDOptimal`) and multi-segment bidding curves containing at least one zero-price
   segment (`IsZeroSegBiDFeasible`, `zeroSegBidCostSet`, `zeroSegBidOptVal`,
   `IsZeroSegBiDOptimal`).
4. **Canonical inclusion and upper-bound relations**: embeddings from `BiD-q`, fixed-price `BiD`,
   and zero-segment-constrained `BiD` into general `BiD`, together with `sInf` optimal-value
   bounds.

## Main declarations

- `Papers.arxiv_2501_18732.IsBiDFeasible`, `Papers.arxiv_2501_18732.bidCostSet`,
  `Papers.arxiv_2501_18732.bidOptVal`, `Papers.arxiv_2501_18732.IsBiDOptimal`.
- `Papers.arxiv_2501_18732.IsBiDQFeasible`, `Papers.arxiv_2501_18732.bidQCostSet`,
  `Papers.arxiv_2501_18732.bidQOptVal`, `Papers.arxiv_2501_18732.IsBiDQOptimal`.
- `Papers.arxiv_2501_18732.IsFixedPriceBiDFeasible`,
  `Papers.arxiv_2501_18732.fixedPriceBidCostSet`,
  `Papers.arxiv_2501_18732.fixedPriceBidOptVal`,
  `Papers.arxiv_2501_18732.IsFixedPriceBiDOptimal`.
- `Papers.arxiv_2501_18732.IsZeroSegBiDFeasible`,
  `Papers.arxiv_2501_18732.zeroSegBidCostSet`,
  `Papers.arxiv_2501_18732.zeroSegBidOptVal`,
  `Papers.arxiv_2501_18732.IsZeroSegBiDOptimal`.
- `Papers.arxiv_2501_18732.bidQCostSet_subset_bidCostSet_one`,
  `Papers.arxiv_2501_18732.bidOptVal_one_le_bidQOptVal`,
  `Papers.arxiv_2501_18732.fixedPriceBidCostSet_subset_bidCostSet`,
  `Papers.arxiv_2501_18732.bidOptVal_le_fixedPriceBidOptVal`,
  `Papers.arxiv_2501_18732.zeroSegBidCostSet_subset_bidCostSet`,
  `Papers.arxiv_2501_18732.bidOptVal_le_zeroSegBidOptVal`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 3: `IsBiDFeasible`, `bidCostSet`, `bidOptVal`,
    `IsBiDOptimal`.
  - Section 4: `IsBiDQFeasible`, `bidQCostSet`, `bidQOptVal`,
    `IsBiDQOptimal`.
  - Section 4 and Section 5:
    `IsFixedPriceBiDFeasible`, `fixedPriceBidCostSet`, `fixedPriceBidOptVal`,
    `IsZeroSegBiDFeasible`, `zeroSegBidCostSet`, `zeroSegBidOptVal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-! ### 1. General Problem BiD -/

section ProblemBiDFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Joint bilevel feasibility for Problem `BiD`: `b` is a valid
`S`-segment VRE bidding curve, `da` is lower-level optimal in the day-ahead market under `b`, and
`rt ω` is real-time feasible under `da` for every scenario `ω`. -/
def IsBiDFeasible (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  b.IsValid M ∧ IsDayAheadOptimal M b.price b.qty da ∧
    ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)

/-- Definitional equality for `IsBiDFeasible`. -/
lemma isBiDFeasible_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDFeasible M b da rt =
      (b.IsValid M ∧ IsDayAheadOptimal M b.price b.qty da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)) := rfl

@[simp, grind =]
lemma isBiDFeasible_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDFeasible M b da rt ↔
      b.IsValid M ∧ IsDayAheadOptimal M b.price b.qty da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := Iff.rfl

end ProblemBiDFeas

section ProblemBiDOpt

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Set of achievable expected two-settlement system costs over all `S`-segment `BiD`-feasible
triples `(b, da, rt)`. -/
def bidCostSet (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) : Set ℝ :=
  {z : ℝ | ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsBiDFeasible M b da rt ∧ z = systemCost M da rt}

/-- Definitional equality for `bidCostSet`. -/
lemma bidCostSet_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    bidCostSet M S =
      {z : ℝ | ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsBiDFeasible M b da rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_bidCostSet_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) (z : ℝ) :
    z ∈ bidCostSet M S ↔
      ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsBiDFeasible M b da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost `S^{BiD}` of Problem `BiD` with `S` bidding segments. -/
noncomputable def bidOptVal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) : ℝ :=
  sInf (bidCostSet M S)

/-- Definitional equality for `bidOptVal`. -/
lemma bidOptVal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    bidOptVal M S = sInf (bidCostSet M S) := rfl

/-- Global bilevel optimality predicate for Problem `BiD`: `(b, da, rt)` is `BiD`-feasible and
achieves the minimum expected two-settlement system cost among all `BiD`-feasible triples. -/
def IsBiDOptimal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsBiDFeasible M b da rt ∧
    ∀ (b' : VreBidCurve Vre T S) (da' : DayAheadDispatch Bus Gen Vre T S)
      (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsBiDFeasible M b' da' rt' → systemCost M da rt ≤ systemCost M da' rt'

/-- Definitional equality for `IsBiDOptimal`. -/
lemma isBiDOptimal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDOptimal M b da rt =
      (IsBiDFeasible M b da rt ∧
        ∀ (b' : VreBidCurve Vre T S) (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsBiDFeasible M b' da' rt' → systemCost M da rt ≤ systemCost M da' rt') := rfl

@[grind =]
lemma isBiDOptimal_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDOptimal M b da rt ↔
      IsBiDFeasible M b da rt ∧
        ∀ (b' : VreBidCurve Vre T S) (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsBiDFeasible M b' da' rt' → systemCost M da rt ≤ systemCost M da' rt' := Iff.rfl

/-- Any `BiD`-feasible triple upper-bounds `bidOptVal M S` when `bidCostSet M S` is bounded
below. -/
theorem bidOptVal_le {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {b : VreBidCurve Vre T S} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hBdd : BddBelow (bidCostSet M S)) (hFeas : IsBiDFeasible M b da rt) :
    bidOptVal M S ≤ systemCost M da rt :=
  csInf_le hBdd ⟨b, da, rt, hFeas, rfl⟩

/-- Any uniform lower bound on `BiD`-feasible expected system costs bounds `bidOptVal M S` below
whenever `bidCostSet M S` is nonempty. -/
theorem le_bidOptVal {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} {m : ℝ}
    (hNe : (bidCostSet M S).Nonempty)
    (hLe : ∀ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
      (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsBiDFeasible M b da rt → m ≤ systemCost M da rt) :
    m ≤ bidOptVal M S := by
  refine le_csInf hNe ?_
  rintro _ ⟨b, da, rt, hFeas, rfl⟩
  exact hLe b da rt hFeas

/-- At any `BiD`-optimal solution `(b, da, rt)`, `bidOptVal M S` equals `systemCost M da rt`. -/
theorem bidOptVal_eq_of_isBiDOptimal {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {b : VreBidCurve Vre T S} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hOpt : IsBiDOptimal M b da rt) :
    bidOptVal M S = systemCost M da rt := by
  rw [isBiDOptimal_iff] at hOpt
  have hLeast : IsLeast (bidCostSet M S) (systemCost M da rt) :=
    ⟨⟨b, da, rt, hOpt.1, rfl⟩, by
      rintro _ ⟨b', da', rt', hFeas', rfl⟩
      exact hOpt.2 b' da' rt' hFeas'⟩
  rw [bidOptVal_def]
  exact hLeast.csInf_eq

end ProblemBiDOpt

/-! ### 2. Quantity-Only Problem BiD-q -/

section ProblemBiDQFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Joint bilevel feasibility for Problem `BiD-q`: single-segment
quantity-only optimization with zero bidding price (`0 ≤ qty k t ≤ \overline{W}_k`), lower-level
day-ahead optimality under zero VRE price, and real-time feasibility across all scenarios. -/
def IsBiDQFeasible (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  (∀ k t, 0 ≤ qty k t) ∧
    (∀ k t, qty k t ≤ (M.vre k).capacity) ∧
    IsDayAheadOptimal M 0 (fun k t _ ↦ qty k t) da ∧
    ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)

/-- Definitional equality for `IsBiDQFeasible`. -/
lemma isBiDQFeasible_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDQFeasible M qty da rt =
      ((∀ k t, 0 ≤ qty k t) ∧
        (∀ k t, qty k t ≤ (M.vre k).capacity) ∧
        IsDayAheadOptimal M 0 (fun k t _ ↦ qty k t) da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)) := rfl

@[simp, grind =]
lemma isBiDQFeasible_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDQFeasible M qty da rt ↔
      (∀ k t, 0 ≤ qty k t) ∧
        (∀ k t, qty k t ≤ (M.vre k).capacity) ∧
        IsDayAheadOptimal M 0 (fun k t _ ↦ qty k t) da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := Iff.rfl

/-- Equivalence between `BiD-q` feasibility and single-segment zero-price `BiD` feasibility. -/
theorem isBiDQFeasible_iff_isBiDFeasible_zeroPrice
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDQFeasible M qty da rt ↔
      IsBiDFeasible M ⟨0, fun k t _ ↦ qty k t⟩ da rt := by
  rw [isBiDQFeasible_iff, isBiDFeasible_iff, VreBidCurve.isValid_iff]
  constructor
  · rintro ⟨hNonneg, hCap, hDA, hRT⟩
    refine ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun k t _ ↦ hNonneg k t, ?_⟩,
      hDA, hRT⟩
    intro k t
    simpa using hCap k t
  · rintro ⟨⟨_, _, hNonneg, hCap⟩, hDA, hRT⟩
    refine ⟨fun k t ↦ hNonneg k t 0, fun k t ↦ ?_, hDA, hRT⟩
    simpa using hCap k t

end ProblemBiDQFeas

section ProblemBiDQOpt

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Set of achievable expected two-settlement system costs over all `BiD-q`-feasible triples. -/
def bidQCostSet (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : Set ℝ :=
  {z : ℝ | ∃ (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsBiDQFeasible M qty da rt ∧ z = systemCost M da rt}

/-- Definitional equality for `bidQCostSet`. -/
lemma bidQCostSet_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    bidQCostSet M =
      {z : ℝ | ∃ (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsBiDQFeasible M qty da rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_bidQCostSet_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (z : ℝ) :
    z ∈ bidQCostSet M ↔
      ∃ (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsBiDQFeasible M qty da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost `S^{BiD-q}` of the quantity-only Problem `BiD-q`. -/
noncomputable def bidQOptVal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : ℝ :=
  sInf (bidQCostSet M)

/-- Definitional equality for `bidQOptVal`. -/
lemma bidQOptVal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    bidQOptVal M = sInf (bidQCostSet M) := rfl

/-- Global bilevel optimality predicate for Problem `BiD-q`. -/
def IsBiDQOptimal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsBiDQFeasible M qty da rt ∧
    ∀ (qty' : Vre → Fin T → ℝ) (da' : DayAheadDispatch Bus Gen Vre T 1)
      (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsBiDQFeasible M qty' da' rt' → systemCost M da rt ≤ systemCost M da' rt'

/-- Definitional equality for `IsBiDQOptimal`. -/
lemma isBiDQOptimal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDQOptimal M qty da rt =
      (IsBiDQFeasible M qty da rt ∧
        ∀ (qty' : Vre → Fin T → ℝ) (da' : DayAheadDispatch Bus Gen Vre T 1)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsBiDQFeasible M qty' da' rt' → systemCost M da rt ≤ systemCost M da' rt') := rfl

@[grind =]
lemma isBiDQOptimal_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDQOptimal M qty da rt ↔
      IsBiDQFeasible M qty da rt ∧
        ∀ (qty' : Vre → Fin T → ℝ) (da' : DayAheadDispatch Bus Gen Vre T 1)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsBiDQFeasible M qty' da' rt' → systemCost M da rt ≤ systemCost M da' rt' := Iff.rfl

/-- Any `BiD-q`-feasible triple upper-bounds `bidQOptVal M` when `bidQCostSet M` is bounded
below. -/
theorem bidQOptVal_le {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {qty : Vre → Fin T → ℝ} {da : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hBdd : BddBelow (bidQCostSet M)) (hFeas : IsBiDQFeasible M qty da rt) :
    bidQOptVal M ≤ systemCost M da rt :=
  csInf_le hBdd ⟨qty, da, rt, hFeas, rfl⟩

/-- Any uniform lower bound on `BiD-q`-feasible expected system costs bounds `bidQOptVal M` below
whenever `bidQCostSet M` is nonempty. -/
theorem le_bidQOptVal {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} {m : ℝ}
    (hNe : (bidQCostSet M).Nonempty)
    (hLe : ∀ (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
      (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsBiDQFeasible M qty da rt → m ≤ systemCost M da rt) :
    m ≤ bidQOptVal M := by
  refine le_csInf hNe ?_
  rintro _ ⟨qty, da, rt, hFeas, rfl⟩
  exact hLe qty da rt hFeas

/-- At any `BiD-q`-optimal solution `(qty, da, rt)`, `bidQOptVal M` equals `systemCost M da rt`. -/
theorem bidQOptVal_eq_of_isBiDQOptimal {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {qty : Vre → Fin T → ℝ} {da : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hOpt : IsBiDQOptimal M qty da rt) :
    bidQOptVal M = systemCost M da rt := by
  rw [isBiDQOptimal_iff] at hOpt
  have hLeast : IsLeast (bidQCostSet M) (systemCost M da rt) :=
    ⟨⟨qty, da, rt, hOpt.1, rfl⟩, by
      rintro _ ⟨qty', da', rt', hFeas', rfl⟩
      exact hOpt.2 qty' da' rt' hFeas'⟩
  rw [bidQOptVal_def]
  exact hLeast.csInf_eq

/-- Every achievable cost of Problem `BiD-q` is achievable by the `1`-segment Problem `BiD`. -/
theorem bidQCostSet_subset_bidCostSet_one
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    bidQCostSet M ⊆ bidCostSet M 1 := by
  rintro z ⟨qty, da, rt, hFeas, rfl⟩
  exact ⟨⟨0, fun k t _ ↦ qty k t⟩, da, rt,
    (isBiDQFeasible_iff_isBiDFeasible_zeroPrice M qty da rt).mp hFeas, rfl⟩

/-- Basic lower bound `S^{BiD}(1) ≤ S^{BiD-q}` for `1`-segment curves. -/
theorem bidOptVal_one_le_bidQOptVal
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (hNe : (bidQCostSet M).Nonempty) (hBdd : BddBelow (bidCostSet M 1)) :
    bidOptVal M 1 ≤ bidQOptVal M :=
  csInf_le_csInf hBdd hNe (bidQCostSet_subset_bidCostSet_one M)

end ProblemBiDQOpt

/-! ### 3. Fixed-Price and Zero-Segment Variants of Problem BiD -/

section VariantsFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Feasibility for Problem `BiD` with given (fixed) VRE segment bidding prices `price`: `qty` is
nonnegative and capacity-bounded, `da` is day-ahead optimal under `(price, qty)`, and `rt ω` is
real-time feasible for every scenario `ω`. -/
def IsFixedPriceBiDFeasible (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  (∀ k t s, 0 ≤ qty k t s) ∧
    (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
    IsDayAheadOptimal M price qty da ∧
    ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)

/-- Definitional equality for `IsFixedPriceBiDFeasible`. -/
lemma isFixedPriceBiDFeasible_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsFixedPriceBiDFeasible M price qty da rt =
      ((∀ k t s, 0 ≤ qty k t s) ∧
        (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
        IsDayAheadOptimal M price qty da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)) := rfl

@[simp, grind =]
lemma isFixedPriceBiDFeasible_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsFixedPriceBiDFeasible M price qty da rt ↔
      (∀ k t s, 0 ≤ qty k t s) ∧
        (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
        IsDayAheadOptimal M price qty da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := Iff.rfl

/-- Feasibility for Problem `BiD` restricted to multi-segment bidding curves where at least one
segment `s` per unit and hour has a zero bidding price (`b.price k t s = 0`). -/
def IsZeroSegBiDFeasible (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsBiDFeasible M b da rt ∧ ∀ k t, ∃ s : Fin S, b.price k t s = 0

/-- Definitional equality for `IsZeroSegBiDFeasible`. -/
lemma isZeroSegBiDFeasible_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsZeroSegBiDFeasible M b da rt =
      (IsBiDFeasible M b da rt ∧ ∀ k t, ∃ s : Fin S, b.price k t s = 0) := rfl

@[simp, grind =]
lemma isZeroSegBiDFeasible_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsZeroSegBiDFeasible M b da rt ↔
      IsBiDFeasible M b da rt ∧ ∀ k t, ∃ s : Fin S, b.price k t s = 0 := Iff.rfl

end VariantsFeas

section VariantsOpt

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Set of achievable expected system costs for Problem `BiD` with fixed bidding prices `price`. -/
def fixedPriceBidCostSet (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) : Set ℝ :=
  {z : ℝ | ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsFixedPriceBiDFeasible M price qty da rt ∧ z = systemCost M da rt}

/-- Definitional equality for `fixedPriceBidCostSet`. -/
lemma fixedPriceBidCostSet_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) :
    fixedPriceBidCostSet M price =
      {z : ℝ | ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsFixedPriceBiDFeasible M price qty da rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_fixedPriceBidCostSet_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (z : ℝ) :
    z ∈ fixedPriceBidCostSet M price ↔
      ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsFixedPriceBiDFeasible M price qty da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost of Problem `BiD` under fixed bidding prices `price`. -/
noncomputable def fixedPriceBidOptVal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) : ℝ :=
  sInf (fixedPriceBidCostSet M price)

/-- Definitional equality for `fixedPriceBidOptVal`. -/
lemma fixedPriceBidOptVal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) :
    fixedPriceBidOptVal M price = sInf (fixedPriceBidCostSet M price) := rfl

/-- Optimality predicate for fixed-price Problem `BiD`. -/
def IsFixedPriceBiDOptimal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsFixedPriceBiDFeasible M price qty da rt ∧
    ∀ (qty' : Vre → Fin T → Fin S → ℝ) (da' : DayAheadDispatch Bus Gen Vre T S)
      (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsFixedPriceBiDFeasible M price qty' da' rt' → systemCost M da rt ≤ systemCost M da' rt'

/-- Definitional equality for `IsFixedPriceBiDOptimal`. -/
lemma isFixedPriceBiDOptimal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsFixedPriceBiDOptimal M price qty da rt =
      (IsFixedPriceBiDFeasible M price qty da rt ∧
        ∀ (qty' : Vre → Fin T → Fin S → ℝ) (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsFixedPriceBiDFeasible M price qty' da' rt' →
            systemCost M da rt ≤ systemCost M da' rt') := rfl

@[grind =]
lemma isFixedPriceBiDOptimal_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsFixedPriceBiDOptimal M price qty da rt ↔
      IsFixedPriceBiDFeasible M price qty da rt ∧
        ∀ (qty' : Vre → Fin T → Fin S → ℝ) (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsFixedPriceBiDFeasible M price qty' da' rt' →
            systemCost M da rt ≤ systemCost M da' rt' := Iff.rfl

/-- At any fixed-price `BiD`-optimal solution `(qty, da, rt)`, `fixedPriceBidOptVal M price` equals
`systemCost M da rt`. -/
theorem fixedPriceBidOptVal_eq_of_isFixedPriceBiDOptimal
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {price qty : Vre → Fin T → Fin S → ℝ} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hOpt : IsFixedPriceBiDOptimal M price qty da rt) :
    fixedPriceBidOptVal M price = systemCost M da rt := by
  rw [isFixedPriceBiDOptimal_iff] at hOpt
  have hLeast : IsLeast (fixedPriceBidCostSet M price) (systemCost M da rt) :=
    ⟨⟨qty, da, rt, hOpt.1, rfl⟩, by
      rintro _ ⟨qty', da', rt', hFeas', rfl⟩
      exact hOpt.2 qty' da' rt' hFeas'⟩
  rw [fixedPriceBidOptVal_def]
  exact hLeast.csInf_eq

/-- Whenever `price` has nonnegative nondecreasing segment prices, every fixed-price `BiD`-feasible
solution yields a valid general `BiD`-feasible solution with the same system cost. -/
theorem fixedPriceBidCostSet_subset_bidCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ}
    (hNonneg : ∀ k t s, 0 ≤ price k t s) (hMono : ∀ k t, Monotone (price k t)) :
    fixedPriceBidCostSet M price ⊆ bidCostSet M S := by
  rintro z ⟨qty, da, rt, hFeas, rfl⟩
  rw [isFixedPriceBiDFeasible_iff] at hFeas
  rcases hFeas with ⟨hQty, hCap, hDA, hRT⟩
  refine ⟨⟨price, qty⟩, da, rt, ?_, rfl⟩
  rw [isBiDFeasible_iff, VreBidCurve.isValid_iff]
  exact ⟨⟨hNonneg, hMono, hQty, hCap⟩, hDA, hRT⟩

/-- Fixing nonnegative nondecreasing bidding prices `price` cannot improve upon the unconstrained
bilevel optimal value `bidOptVal M S`. -/
theorem bidOptVal_le_fixedPriceBidOptVal
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ}
    (hNonneg : ∀ k t s, 0 ≤ price k t s) (hMono : ∀ k t, Monotone (price k t))
    (hNe : (fixedPriceBidCostSet M price).Nonempty)
    (hBdd : BddBelow (bidCostSet M S)) :
    bidOptVal M S ≤ fixedPriceBidOptVal M price :=
  csInf_le_csInf hBdd hNe (fixedPriceBidCostSet_subset_bidCostSet M hNonneg hMono)

/-- Set of achievable expected system costs for Problem `BiD` with at least one zero-price segment
per unit and period. -/
def zeroSegBidCostSet (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) : Set ℝ :=
  {z : ℝ | ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsZeroSegBiDFeasible M b da rt ∧ z = systemCost M da rt}

/-- Definitional equality for `zeroSegBidCostSet`. -/
lemma zeroSegBidCostSet_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    zeroSegBidCostSet M S =
      {z : ℝ | ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsZeroSegBiDFeasible M b da rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_zeroSegBidCostSet_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ)
    (z : ℝ) :
    z ∈ zeroSegBidCostSet M S ↔
      ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsZeroSegBiDFeasible M b da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost of Problem `BiD` restricted to curves with at least one
zero-price segment. -/
noncomputable def zeroSegBidOptVal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (S : ℕ) : ℝ :=
  sInf (zeroSegBidCostSet M S)

/-- Definitional equality for `zeroSegBidOptVal`. -/
lemma zeroSegBidOptVal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    zeroSegBidOptVal M S = sInf (zeroSegBidCostSet M S) := rfl

/-- Optimality predicate for zero-segment-constrained Problem `BiD`. -/
def IsZeroSegBiDOptimal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsZeroSegBiDFeasible M b da rt ∧
    ∀ (b' : VreBidCurve Vre T S) (da' : DayAheadDispatch Bus Gen Vre T S)
      (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsZeroSegBiDFeasible M b' da' rt' → systemCost M da rt ≤ systemCost M da' rt'

/-- Definitional equality for `IsZeroSegBiDOptimal`. -/
lemma isZeroSegBiDOptimal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsZeroSegBiDOptimal M b da rt =
      (IsZeroSegBiDFeasible M b da rt ∧
        ∀ (b' : VreBidCurve Vre T S) (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsZeroSegBiDFeasible M b' da' rt' → systemCost M da rt ≤ systemCost M da' rt') := rfl

@[grind =]
lemma isZeroSegBiDOptimal_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsZeroSegBiDOptimal M b da rt ↔
      IsZeroSegBiDFeasible M b da rt ∧
        ∀ (b' : VreBidCurve Vre T S) (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsZeroSegBiDFeasible M b' da' rt' → systemCost M da rt ≤ systemCost M da' rt' := Iff.rfl

/-- At any zero-segment `BiD`-optimal solution `(b, da, rt)`, `zeroSegBidOptVal M S` equals
`systemCost M da rt`. -/
theorem zeroSegBidOptVal_eq_of_isZeroSegBiDOptimal
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {b : VreBidCurve Vre T S} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hOpt : IsZeroSegBiDOptimal M b da rt) :
    zeroSegBidOptVal M S = systemCost M da rt := by
  rw [isZeroSegBiDOptimal_iff] at hOpt
  have hLeast : IsLeast (zeroSegBidCostSet M S) (systemCost M da rt) :=
    ⟨⟨b, da, rt, hOpt.1, rfl⟩, by
      rintro _ ⟨b', da', rt', hFeas', rfl⟩
      exact hOpt.2 b' da' rt' hFeas'⟩
  rw [zeroSegBidOptVal_def]
  exact hLeast.csInf_eq

/-- Every achievable cost of zero-segment-constrained `BiD` is achievable by general `BiD`. -/
theorem zeroSegBidCostSet_subset_bidCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    zeroSegBidCostSet M S ⊆ bidCostSet M S := by
  rintro z ⟨b, da, rt, hFeas, rfl⟩
  rw [isZeroSegBiDFeasible_iff] at hFeas
  exact ⟨b, da, rt, hFeas.1, rfl⟩

/-- Restricting `BiD` to curves containing a zero-price segment cannot reduce `bidOptVal M S`. -/
theorem bidOptVal_le_zeroSegBidOptVal
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ)
    (hNe : (zeroSegBidCostSet M S).Nonempty)
    (hBdd : BddBelow (bidCostSet M S)) :
    bidOptVal M S ≤ zeroSegBidOptVal M S :=
  csInf_le_csInf hBdd hNe (zeroSegBidCostSet_subset_bidCostSet M S)

end VariantsOpt

end Papers.arxiv_2501_18732
