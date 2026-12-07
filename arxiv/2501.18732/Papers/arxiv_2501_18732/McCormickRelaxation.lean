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

public import PaperLib.Optimization.Convex.PerspectiveCut.Basic
public import Papers.arxiv_2501_18732.BilevelOpt
public import Papers.arxiv_2501_18732.DamDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# McCormick-Envelope LP Relaxation of Fixed-Price Problem BiD (`arXiv:2501.18732v2`, Sec. 5.1)

Formalizes the scaled bilinear McCormick envelope relaxation of the strong-duality reformulation
for fixed-price Problem `BiD` from Section 5.1 (`\label{section:givenprice}`, `\subsection{Solution
Method}`) of Zhao, Delikaraoglou, Dvorkin, Lamadrid L., and Botterud (`arXiv:2501.18732v2`):

1. **Scaled McCormick envelopes (`IsScaledBilinearMcCormick`)**: linearizes the bilinear product
   `\overline{\lambda}_{k,t,s}^W \cdot W_{k,t,s}` on `[0, \overline{W}_k] × [0, \lambda^{\max}]`,
   bridged to `Optimization.IsBilinearMcCormick`
   (`isScaledBilinearMcCormick_iff_isBilinearMcCormick`) and verified sound on box domains
   (`isScaledBilinearMcCormick_mul_of_box`).
2. **Linear programming relaxation (`IsBiDMcCormickFeasible`)**: replaces lower-level optimality
   with primal feasibility, dual feasibility, linearized zero duality gap, and McCormick envelope
   inequalities.
3. **Relaxation soundness, zero-gap exactness, and global lower bound**:
   - `fixedPriceBiDFeasible_to_biDMcCormickFeasible`: every bounded fixed-price `BiD`-feasible
     solution lifts to `IsBiDMcCormickFeasible` with identical expected system cost.
   - `isFixedPriceBiDFeasible_of_biDMcCormickFeasible_exact`: zero McCormick gap recovers exact
     bilevel feasibility.
   - `bidMcCormickOptVal_le_fixedPriceBidOptValBounded`: `S^{LP-MC} ≤ S^{BiD}(C^W)`.

## Main declarations

- `Papers.arxiv_2501_18732.IsScaledBilinearMcCormick`,
  `Papers.arxiv_2501_18732.isScaledBilinearMcCormick_iff_isBilinearMcCormick`,
  `Papers.arxiv_2501_18732.isScaledBilinearMcCormick_mul_of_box`.
- `Papers.arxiv_2501_18732.IsBiDMcCormickFeasible`,
  `Papers.arxiv_2501_18732.fixedPriceBiDFeasible_to_biDMcCormickFeasible`,
  `Papers.arxiv_2501_18732.isFixedPriceBiDFeasible_of_biDMcCormickFeasible_exact`.
- `Papers.arxiv_2501_18732.fixedPriceBidCostSetBounded`,
  `Papers.arxiv_2501_18732.fixedPriceBidOptValBounded`,
  `Papers.arxiv_2501_18732.bidMcCormickCostSet`,
  `Papers.arxiv_2501_18732.bidMcCormickOptVal`,
  `Papers.arxiv_2501_18732.fixedPriceBidCostSetBounded_subset_bidMcCormickCostSet`,
  `Papers.arxiv_2501_18732.bidMcCormickOptVal_le_fixedPriceBidOptValBounded`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 5.1 (`\label{section:givenprice}`, `\subsection{Solution Method}`):
    McCormick-envelope LP relaxation `IsBiDMcCormickFeasible`, relaxation lifting
    `fixedPriceBiDFeasible_to_biDMcCormickFeasible`, exactness under zero gap
    `isFixedPriceBiDFeasible_of_biDMcCormickFeasible_exact`, and global LP relaxation bound
    `bidMcCormickOptVal_le_fixedPriceBidOptValBounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

open Optimization PaperLib.Optimization

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-! ### 1. Scaled McCormick Envelopes -/

section McCormickRelaxation

/-- Four-inequality McCormick envelope linearizing the bilinear product `w = z * u` on the box
`[0, zMax] × [0, uMax]`:
`0 ≤ w`, `w ≤ uMax * z`, `w ≤ zMax * u`, and `zMax * u + uMax * z - zMax * uMax ≤ w`. -/
def IsScaledBilinearMcCormick (z u w zMax uMax : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ uMax * z ∧ w ≤ zMax * u ∧ zMax * u + uMax * z - zMax * uMax ≤ w

/-- Definitional equality for `IsScaledBilinearMcCormick`. -/
lemma isScaledBilinearMcCormick_def (z u w zMax uMax : ℝ) :
    IsScaledBilinearMcCormick z u w zMax uMax =
      (0 ≤ w ∧ w ≤ uMax * z ∧ w ≤ zMax * u ∧ zMax * u + uMax * z - zMax * uMax ≤ w) := rfl

@[simp, grind =]
lemma isScaledBilinearMcCormick_iff (z u w zMax uMax : ℝ) :
    IsScaledBilinearMcCormick z u w zMax uMax ↔
      0 ≤ w ∧ w ≤ uMax * z ∧ w ≤ zMax * u ∧ zMax * u + uMax * z - zMax * uMax ≤ w := Iff.rfl

/-- Normalization bridge to `Optimization.IsBilinearMcCormick`: for positive upper bound `0 < zMax`,
`IsScaledBilinearMcCormick z u w zMax uMax` is equivalent to
`Optimization.IsBilinearMcCormick (z / zMax) u (w / zMax) 0 uMax`. -/
theorem isScaledBilinearMcCormick_iff_isBilinearMcCormick
    {z u w zMax uMax : ℝ} (hzPos : 0 < zMax) :
    IsScaledBilinearMcCormick z u w zMax uMax ↔
      IsBilinearMcCormick (z / zMax) u (w / zMax) 0 uMax := by
  rw [isScaledBilinearMcCormick_iff, isBilinearMcCormick_iff]
  simp only [zero_mul, sub_zero]
  have hzNe : zMax ≠ 0 := hzPos.ne'
  constructor
  · rintro ⟨hw0, hwZ, hwU, hLo⟩
    refine ⟨div_nonneg hw0 hzPos.le, ?_, ?_, (div_le_iff₀ hzPos).mpr (by linarith)⟩
    · calc
        w / zMax ≤ (uMax * z) / zMax := div_le_div_of_nonneg_right hwZ hzPos.le
        _ = uMax * (z / zMax) := by ring
    · have hMul : u * zMax - uMax * (zMax - z) ≤ w := by linarith
      calc
        u - uMax * (1 - z / zMax)
            = (u * zMax - uMax * (zMax - z)) / zMax := by field_simp [hzNe]
        _ ≤ w / zMax := div_le_div_of_nonneg_right hMul hzPos.le
  · rintro ⟨hw0, hwZ, hLo, hwU⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := mul_nonneg hw0 hzPos.le
      rwa [div_mul_cancel₀ _ hzNe] at h
    · have h := mul_le_mul_of_nonneg_right hwZ hzPos.le
      have hLhs : (w / zMax) * zMax = w := div_mul_cancel₀ _ hzNe
      have hRhs : uMax * (z / zMax) * zMax = uMax * z := by
        rw [mul_assoc, div_mul_cancel₀ _ hzNe]
      rwa [hLhs, hRhs] at h
    · have h := mul_le_mul_of_nonneg_right hwU hzPos.le
      rw [div_mul_cancel₀ _ hzNe] at h
      linarith
    · have h := mul_le_mul_of_nonneg_right hLo hzPos.le
      have hLhs : (u - uMax * (1 - z / zMax)) * zMax = zMax * u + uMax * z - zMax * uMax := by
        field_simp [hzNe]
        ring
      rw [hLhs, div_mul_cancel₀ _ hzNe] at h
      exact h

/-- Soundness of the scaled McCormick envelope on `[0, zMax] × [0, uMax]`: for any `0 ≤ z ≤ zMax`
and `0 ≤ u ≤ uMax`, the true product `z * u` satisfies
`IsScaledBilinearMcCormick z u (z * u) zMax uMax`. -/
theorem isScaledBilinearMcCormick_mul_of_box
    {z u zMax uMax : ℝ} (hz0 : 0 ≤ z) (hzMax : z ≤ zMax) (hu0 : 0 ≤ u) (huMax : u ≤ uMax) :
    IsScaledBilinearMcCormick z u (z * u) zMax uMax := by
  by_cases hzPos : 0 < zMax
  · have hMC := isBilinearMcCormick_mul_of_unit_box
      (div_nonneg hz0 hzPos.le) ((div_le_one hzPos).mpr hzMax) hu0 huMax
    have hEq : (z / zMax) * u = (z * u) / zMax := by ring
    rw [hEq] at hMC
    exact (isScaledBilinearMcCormick_iff_isBilinearMcCormick hzPos).mpr hMC
  · have hzZero : z = 0 := le_antisymm (hzMax.trans (not_lt.mp hzPos)) hz0
    have hzMaxZero : zMax = 0 := le_antisymm (not_lt.mp hzPos) (hz0.trans hzMax)
    subst hzZero hzMaxZero
    rw [isScaledBilinearMcCormick_iff]
    norm_num

/-! ### 2. McCormick LP Relaxation of Fixed-Price Problem BiD -/

section LinearRelaxation

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- **McCormick-envelope LP relaxation feasibility (`IsBiDMcCormickFeasible`, Section 5.1)** for
fixed-price Problem `BiD`:
1. Offer bounds: `0 ≤ qty k t s` and `\sum_s qty k t s ≤ \overline{W}_k`.
2. Lower-level primal and dual feasibility: `IsDayAheadFeasible M qty da` and
   `IsDayAheadDualFeasible M price dual`, with dual variable bound
   `dual.vreHi k t s ≤ lamMax k t s`.
3. Linearized strong-duality equality:
   `daBidCost M price da = daDualFixedObj M dual - ∑ k, ∑ t, ∑ s, w k t s`.
4. Scaled McCormick envelopes linearizing `w k t s = qty k t s * dual.vreHi k t s` on
   `[0, \overline{W}_k] × [0, lamMax k t s]`.
5. Scenario-indexed real-time feasibility: `∀ ω, IsRealTimeFeasible M ω da (rt ω)`.

Every constraint and the objective `systemCost M da rt` are purely linear in the decision
variables `(qty, da, dual, w, rt)`. -/
def IsBiDMcCormickFeasible
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax qty : Vre → Fin T → Fin S → ℝ)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (dual : DayAheadDual Bus Gen Vre Line T S)
    (w : Vre → Fin T → Fin S → ℝ)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  (∀ k t s, 0 ≤ qty k t s) ∧
    (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
    IsDayAheadFeasible M qty da ∧
    IsDayAheadDualFeasible M price dual ∧
    (∀ k t s, dual.vreHi k t s ≤ lamMax k t s) ∧
    (daBidCost M price da =
      daDualFixedObj M dual - ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, w k t s) ∧
    (∀ k t s, IsScaledBilinearMcCormick (qty k t s) (dual.vreHi k t s) (w k t s)
      (M.vre k).capacity (lamMax k t s)) ∧
    (∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω))

/-- Definitional equality for `IsBiDMcCormickFeasible`. -/
lemma isBiDMcCormickFeasible_def
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax qty : Vre → Fin T → Fin S → ℝ)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (dual : DayAheadDual Bus Gen Vre Line T S)
    (w : Vre → Fin T → Fin S → ℝ)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDMcCormickFeasible M price lamMax qty da dual w rt =
      ((∀ k t s, 0 ≤ qty k t s) ∧
        (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
        IsDayAheadFeasible M qty da ∧
        IsDayAheadDualFeasible M price dual ∧
        (∀ k t s, dual.vreHi k t s ≤ lamMax k t s) ∧
        (daBidCost M price da =
          daDualFixedObj M dual - ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, w k t s) ∧
        (∀ k t s, IsScaledBilinearMcCormick (qty k t s) (dual.vreHi k t s) (w k t s)
          (M.vre k).capacity (lamMax k t s)) ∧
        (∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω))) := rfl

@[simp, grind =]
lemma isBiDMcCormickFeasible_iff
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax qty : Vre → Fin T → Fin S → ℝ)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (dual : DayAheadDual Bus Gen Vre Line T S)
    (w : Vre → Fin T → Fin S → ℝ)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsBiDMcCormickFeasible M price lamMax qty da dual w rt ↔
      (∀ k t s, 0 ≤ qty k t s) ∧
        (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
        IsDayAheadFeasible M qty da ∧
        IsDayAheadDualFeasible M price dual ∧
        (∀ k t s, dual.vreHi k t s ≤ lamMax k t s) ∧
        (daBidCost M price da =
          daDualFixedObj M dual - ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, w k t s) ∧
        (∀ k t s, IsScaledBilinearMcCormick (qty k t s) (dual.vreHi k t s) (w k t s)
          (M.vre k).capacity (lamMax k t s)) ∧
        (∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)) := Iff.rfl

/-- **Soundness of the Strong-Duality + McCormick Relaxation (Section 5.1)**: any fixed-price
`BiD`-feasible tuple `(qty, da, rt)` satisfying the dual bound `dual.vreHi ≤ lamMax` lifts to a
McCormick LP relaxation feasible solution `(qty, da, dual, w, rt)` with identical expected
two-settlement system cost. -/
theorem fixedPriceBiDFeasible_to_biDMcCormickFeasible
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price lamMax qty : Vre → Fin T → Fin S → ℝ}
    {da : DayAheadDispatch Bus Gen Vre T S}
    {dual : DayAheadDual Bus Gen Vre Line T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsFixedPriceBiDFeasible M price qty da rt)
    (hDual : IsDayAheadDualFeasible M price dual)
    (hGap : daDualObj M qty dual = daBidCost M price da)
    (hLamMax : ∀ k t s, dual.vreHi k t s ≤ lamMax k t s) :
    IsBiDMcCormickFeasible M price lamMax qty da dual
      (fun k t s ↦ qty k t s * dual.vreHi k t s) rt := by
  rw [isFixedPriceBiDFeasible_iff] at hFeas
  rcases hFeas with ⟨hQtyNonneg, hQtyCap, hDAOpt, hRT⟩
  have hDAOpt' := (isDayAheadOptimal_iff M price qty da).mp hDAOpt
  have hDual' := (isDayAheadDualFeasible_iff M price dual).mp hDual
  have hNonneg' := (DayAheadDual.nonneg_iff dual).mp hDual'.1
  rw [isBiDMcCormickFeasible_iff]
  refine ⟨hQtyNonneg, hQtyCap, hDAOpt'.1, hDual, hLamMax, ?_, ?_, hRT⟩
  · rw [← daDualObj_eq_fixed_sub_vre, hGap]
  · intro k t s
    have hQtyLeCap : qty k t s ≤ (M.vre k).capacity := by
      have hSingle : qty k t s ≤ ∑ s' : Fin S, qty k t s' :=
        Finset.single_le_sum (fun s' _ ↦ hQtyNonneg k t s') (Finset.mem_univ s)
      exact hSingle.trans (hQtyCap k t)
    have hDualVreNonneg : 0 ≤ dual.vreHi k t s := hNonneg'.2.2.2.2.2.1 k t s
    exact isScaledBilinearMcCormick_mul_of_box
      (hQtyNonneg k t s) hQtyLeCap hDualVreNonneg (hLamMax k t s)

/-- **Zero-gap exactness of the McCormick LP relaxation**: if a McCormick-relaxed solution
`(qty, da, dual, w, rt)` has zero bilinear relaxation gap (`w k t s = qty k t s * dual.vreHi k t s`
for all `k, t, s`), then `(qty, da, rt)` is an exact fixed-price `BiD`-feasible solution. -/
theorem isFixedPriceBiDFeasible_of_biDMcCormickFeasible_exact
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price lamMax qty : Vre → Fin T → Fin S → ℝ}
    {da : DayAheadDispatch Bus Gen Vre T S}
    {dual : DayAheadDual Bus Gen Vre Line T S}
    {w : Vre → Fin T → Fin S → ℝ}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hMC : IsBiDMcCormickFeasible M price lamMax qty da dual w rt)
    (hExact : ∀ k t s, w k t s = qty k t s * dual.vreHi k t s) :
    IsFixedPriceBiDFeasible M price qty da rt := by
  rw [isBiDMcCormickFeasible_iff] at hMC
  rcases hMC with ⟨hQtyNonneg, hQtyCap, hDAPrimal, hDual, _, hStrongEq, _, hRT⟩
  have hGap : daBidCost M price da = daDualObj M qty dual := by
    rw [daDualObj_eq_fixed_sub_vre]
    simp_rw [← hExact]
    exact hStrongEq
  rw [isFixedPriceBiDFeasible_iff]
  exact ⟨hQtyNonneg, hQtyCap,
    (isDayAheadOptimal_iff_exists_isDayAheadDualFeasible_eq M price qty da).mpr
      ⟨hDAPrimal, dual, hDual, hGap⟩,
    hRT⟩

section RelaxationValues

variable [Fintype Scenario]

/-- Bounded fixed-price `BiD` cost set where the lower-level DAM admits a dual feasible
solution bounded above by `lamMax`. -/
def fixedPriceBidCostSetBounded
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) : Set ℝ :=
  {z : ℝ | ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (dual : DayAheadDual Bus Gen Vre Line T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsFixedPriceBiDFeasible M price qty da rt ∧
      IsDayAheadDualFeasible M price dual ∧
      daDualObj M qty dual = daBidCost M price da ∧
      (∀ k t s, dual.vreHi k t s ≤ lamMax k t s) ∧
      z = systemCost M da rt}

/-- Definitional equality for `fixedPriceBidCostSetBounded`. -/
lemma fixedPriceBidCostSetBounded_def
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) :
    fixedPriceBidCostSetBounded M price lamMax =
      {z : ℝ | ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
        (dual : DayAheadDual Bus Gen Vre Line T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsFixedPriceBiDFeasible M price qty da rt ∧
          IsDayAheadDualFeasible M price dual ∧
          daDualObj M qty dual = daBidCost M price da ∧
          (∀ k t s, dual.vreHi k t s ≤ lamMax k t s) ∧
          z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_fixedPriceBidCostSetBounded_iff
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) (z : ℝ) :
    z ∈ fixedPriceBidCostSetBounded M price lamMax ↔
      ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
        (dual : DayAheadDual Bus Gen Vre Line T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsFixedPriceBiDFeasible M price qty da rt ∧
          IsDayAheadDualFeasible M price dual ∧
          daDualObj M qty dual = daBidCost M price da ∧
          (∀ k t s, dual.vreHi k t s ≤ lamMax k t s) ∧
          z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost of bounded fixed-price `BiD`. -/
noncomputable def fixedPriceBidOptValBounded
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) : ℝ :=
  sInf (fixedPriceBidCostSetBounded M price lamMax)

/-- Definitional equality for `fixedPriceBidOptValBounded`. -/
lemma fixedPriceBidOptValBounded_def
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) :
    fixedPriceBidOptValBounded M price lamMax =
      sInf (fixedPriceBidCostSetBounded M price lamMax) := rfl

/-- Set of achievable expected system costs under the McCormick-envelope LP relaxation
`IsBiDMcCormickFeasible`. -/
def bidMcCormickCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) : Set ℝ :=
  {z : ℝ | ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
    (dual : DayAheadDual Bus Gen Vre Line T S)
    (w : Vre → Fin T → Fin S → ℝ)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsBiDMcCormickFeasible M price lamMax qty da dual w rt ∧ z = systemCost M da rt}

/-- Definitional equality for `bidMcCormickCostSet`. -/
lemma bidMcCormickCostSet_def
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) :
    bidMcCormickCostSet M price lamMax =
      {z : ℝ | ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
        (dual : DayAheadDual Bus Gen Vre Line T S)
        (w : Vre → Fin T → Fin S → ℝ)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsBiDMcCormickFeasible M price lamMax qty da dual w rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_bidMcCormickCostSet_iff
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) (z : ℝ) :
    z ∈ bidMcCormickCostSet M price lamMax ↔
      ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S)
        (dual : DayAheadDual Bus Gen Vre Line T S)
        (w : Vre → Fin T → Fin S → ℝ)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsBiDMcCormickFeasible M price lamMax qty da dual w rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost `S^{LP-MC}` of the McCormick-envelope LP relaxation of
fixed-price `BiD` (Section 5.1). -/
noncomputable def bidMcCormickOptVal
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) : ℝ :=
  sInf (bidMcCormickCostSet M price lamMax)

/-- Definitional equality for `bidMcCormickOptVal`. -/
lemma bidMcCormickOptVal_def
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) :
    bidMcCormickOptVal M price lamMax = sInf (bidMcCormickCostSet M price lamMax) := rfl

/-- Inclusion of bounded fixed-price `BiD` achievable costs into the McCormick LP relaxation
achievable cost set. -/
theorem fixedPriceBidCostSetBounded_subset_bidMcCormickCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price lamMax : Vre → Fin T → Fin S → ℝ) :
    fixedPriceBidCostSetBounded M price lamMax ⊆ bidMcCormickCostSet M price lamMax := by
  rintro z ⟨qty, da, dual, rt, hFeas, hDual, hGap, hLamMax, rfl⟩
  exact ⟨qty, da, dual, fun k t s ↦ qty k t s * dual.vreHi k t s, rt,
    fixedPriceBiDFeasible_to_biDMcCormickFeasible M hFeas hDual hGap hLamMax, rfl⟩

/-- **Global LP relaxation lower bound (`S^{LP-MC} ≤ S^{BiD}(C^W)` for bounded dual multipliers,
Section 5.1)**: whenever `fixedPriceBidCostSetBounded M price lamMax` is nonempty and
`bidMcCormickCostSet M price lamMax` is bounded below, the McCormick LP relaxation lower-bounds
the fixed-price bilevel optimal value. -/
theorem bidMcCormickOptVal_le_fixedPriceBidOptValBounded
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price lamMax : Vre → Fin T → Fin S → ℝ}
    (hBdd : BddBelow (bidMcCormickCostSet M price lamMax))
    (hNe : (fixedPriceBidCostSetBounded M price lamMax).Nonempty) :
    bidMcCormickOptVal M price lamMax ≤ fixedPriceBidOptValBounded M price lamMax := by
  rw [bidMcCormickOptVal_def, fixedPriceBidOptValBounded_def]
  exact csInf_le_csInf hBdd hNe
    (fixedPriceBidCostSetBounded_subset_bidMcCormickCostSet M price lamMax)

end RelaxationValues

end LinearRelaxation

end McCormickRelaxation

end Papers.arxiv_2501_18732
