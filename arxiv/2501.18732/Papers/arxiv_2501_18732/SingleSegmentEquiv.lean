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

public import Papers.arxiv_2501_18732.BilevelOpt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equivalence of Multi-Segment BiD and Single-Segment Zero-Price BiD-q (`arXiv:2501.18732v2`)

Formalizes the main theoretical equivalence results from Section 4 and Appendix A of Zhao,
Delikaraoglou, Dvorkin, Lamadrid L., and Botterud (`arXiv:2501.18732v2`):

1. **Collapse from `S`-segment `BiD` to single-segment zero-price `BiD-q` (Appendix A)**:
   given any multi-segment day-ahead optimal dispatch `da` under nonnegative bidding prices
   `price`, collapsing VRE dispatches to `W†_{k,t} = \sum_s p_{k,t,s}^{W\star}` with zero bidding
   price preserves lower-level day-ahead optimality (`isDayAheadOptimal_zero_singleSegCollapseDA`),
   real-time feasibility, and expected system cost.
2. **Embedding from `BiD-q` into `S`-segment curves with a zero-price segment**: placing the
   single-segment quantity offer into any zero-price segment `s₀` (with zero offered quantity on
   other segments) preserves lower-level day-ahead optimality whenever all segment prices are
   nonnegative (`isDayAheadOptimal_singleSegEmbedDA`).
3. **Theorem 1 (`\label{prop:same}`, Section 4 & Appendix A)**: for any positive number of
   segments `S` (`[NeZero S]`), Problems `BiD` and `BiD-q` have identical achievable cost sets
   (`bidCostSet_eq_bidQCostSet`), identical optimal expected system costs `S^{BiD} = S^{BiD-q}`
   (`bidOptVal_eq_bidQOptVal`), and equivalent attainment
   (`exists_isBiDOptimal_iff_exists_isBiDQOptimal`).
4. **Corollary 1 (`\label{rem}`, Section 4)**: for multi-segment bidding curves (`S ≥ 2`, or any
   `[NeZero S]`), whether prices are decision variables with at least one zero-price segment
   (`zeroSegBidOptVal_eq_bidOptVal`, `zeroSegBidOptVal_eq_bidOptVal_of_two_le`) or fixed
   nonnegative prices with at least one zero-price segment
   (`fixedPriceBidOptVal_eq_bidOptVal_of_exists_zero_price`,
   `fixedPriceBidOptVal_eq_bidOptVal_of_two_le_of_exists_zero_price`), the optimal expected
   system cost equals `S^{BiD}`.

## Main declarations

- `Papers.arxiv_2501_18732.singleSegCollapseQty`,
  `Papers.arxiv_2501_18732.singleSegCollapseDA`,
  `Papers.arxiv_2501_18732.isDayAheadOptimal_zero_singleSegCollapseDA`.
- `Papers.arxiv_2501_18732.singleSegEmbedQty`,
  `Papers.arxiv_2501_18732.singleSegEmbedDA`,
  `Papers.arxiv_2501_18732.isDayAheadOptimal_singleSegEmbedDA`.
- `Papers.arxiv_2501_18732.bidCostSet_eq_bidQCostSet`,
  `Papers.arxiv_2501_18732.bidOptVal_eq_bidQOptVal`,
  `Papers.arxiv_2501_18732.exists_isBiDOptimal_iff_exists_isBiDQOptimal`.
- `Papers.arxiv_2501_18732.zeroSegBidCostSet_eq_bidCostSet`,
  `Papers.arxiv_2501_18732.zeroSegBidOptVal_eq_bidOptVal`,
  `Papers.arxiv_2501_18732.zeroSegBidOptVal_eq_bidOptVal_of_two_le`,
  `Papers.arxiv_2501_18732.fixedPriceBidCostSet_eq_bidCostSet_of_exists_zero_price`,
  `Papers.arxiv_2501_18732.fixedPriceBidOptVal_eq_bidOptVal_of_exists_zero_price`,
  `Papers.arxiv_2501_18732.fixedPriceBidOptVal_eq_bidOptVal_of_two_le_of_exists_zero_price`,
  `Papers.arxiv_2501_18732.fixedPriceBidOptVal_eq_bidOptVal_of_zero_first_seg`,
  `Papers.arxiv_2501_18732.bidOptVal_le_fixedPriceBidOptVal_of_nonneg`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Appendix A (`\label{eq:proofint2}`--`\label{eq:proofint1}`): `singleSegCollapseQty`,
    `singleSegCollapseDA`, `isDayAheadOptimal_zero_singleSegCollapseDA`, `biDFeasible_to_biDQ`.
  - Section 4, Theorem 1: `bidCostSet_eq_bidQCostSet`,
    `bidOptVal_eq_bidQOptVal`, `exists_isBiDOptimal_iff_exists_isBiDQOptimal`.
  - Section 4, Corollary 1: `zeroSegBidCostSet_eq_bidCostSet`,
    `zeroSegBidOptVal_eq_bidOptVal`, `zeroSegBidOptVal_eq_bidOptVal_of_two_le`,
    `fixedPriceBidOptVal_eq_bidOptVal_of_exists_zero_price`,
    `fixedPriceBidOptVal_eq_bidOptVal_of_two_le_of_exists_zero_price`,
    `fixedPriceBidOptVal_eq_bidOptVal_of_zero_first_seg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-! ### 1. Collapse from Multi-Segment BiD to Single-Segment BiD-q -/

section CollapseToSingle

/-- Total day-ahead VRE dispatch `W†_{k,t} = \sum_s p_{k,t,s}^W` aggregated across segments. -/
def singleSegCollapseQty (da : DayAheadDispatch Bus Gen Vre T S) : Vre → Fin T → ℝ :=
  fun k t ↦ ∑ s : Fin S, da.vrePower k t s

/-- Definitional equality for `singleSegCollapseQty`. -/
lemma singleSegCollapseQty_def (da : DayAheadDispatch Bus Gen Vre T S) :
    singleSegCollapseQty da = fun k t ↦ ∑ s : Fin S, da.vrePower k t s := rfl

@[simp, grind =]
lemma singleSegCollapseQty_apply (da : DayAheadDispatch Bus Gen Vre T S) (k : Vre) (t : Fin T) :
    singleSegCollapseQty da k t = ∑ s : Fin S, da.vrePower k t s := rfl

/-- Single-segment day-ahead dispatch `\Phi^{DA†}` obtained by aggregating VRE segment dispatches
into a single segment while preserving all conventional, commitment, start-up, and angle
decisions. -/
def singleSegCollapseDA (da : DayAheadDispatch Bus Gen Vre T S) :
    DayAheadDispatch Bus Gen Vre T 1 where
  genPower := da.genPower
  vrePower := fun k t _ ↦ ∑ s : Fin S, da.vrePower k t s
  commit := da.commit
  startCost := da.startCost
  angle := da.angle

/-- Definitional equality for `singleSegCollapseDA`. -/
lemma singleSegCollapseDA_def (da : DayAheadDispatch Bus Gen Vre T S) :
    singleSegCollapseDA da =
      { genPower := da.genPower
        vrePower := fun k t _ ↦ ∑ s : Fin S, da.vrePower k t s
        commit := da.commit
        startCost := da.startCost
        angle := da.angle } := rfl

@[simp, grind =]
lemma singleSegCollapseDA_genPower (da : DayAheadDispatch Bus Gen Vre T S) :
    (singleSegCollapseDA da).genPower = da.genPower := rfl

@[simp, grind =]
lemma singleSegCollapseDA_vrePower (da : DayAheadDispatch Bus Gen Vre T S)
    (k : Vre) (t : Fin T) (s : Fin 1) :
    (singleSegCollapseDA da).vrePower k t s = ∑ s' : Fin S, da.vrePower k t s' := rfl

@[simp, grind =]
lemma singleSegCollapseDA_commit (da : DayAheadDispatch Bus Gen Vre T S) :
    (singleSegCollapseDA da).commit = da.commit := rfl

@[simp, grind =]
lemma singleSegCollapseDA_startCost (da : DayAheadDispatch Bus Gen Vre T S) :
    (singleSegCollapseDA da).startCost = da.startCost := rfl

@[simp, grind =]
lemma singleSegCollapseDA_angle (da : DayAheadDispatch Bus Gen Vre T S) :
    (singleSegCollapseDA da).angle = da.angle := rfl

section CollapseFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Collapsing a day-ahead feasible dispatch `da` preserves day-ahead feasibility under the
aggregated VRE offer `W†_{k,t} = \sum_s p_{k,t,s}^W`. -/
theorem isDayAheadFeasible_singleSegCollapseDA
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {qty : Vre → Fin T → Fin S → ℝ} {da : DayAheadDispatch Bus Gen Vre T S}
    (hDA : IsDayAheadFeasible M qty da) :
    IsDayAheadFeasible M (fun k t _ ↦ singleSegCollapseQty da k t)
      (singleSegCollapseDA da) := by
  rw [isDayAheadFeasible_iff] at hDA ⊢
  rcases hDA with ⟨hBal, hLine, hVre, hGen, hCom, hSu1, hSu2, hRampDn, hRampUp⟩
  refine ⟨?_, hLine, ?_, hGen, hCom, hSu1, hSu2, hRampDn, hRampUp⟩
  · intro n t
    simpa using hBal n t
  · intro k t _
    have hNonneg : 0 ≤ singleSegCollapseQty da k t :=
      Finset.sum_nonneg fun s _ ↦ (hVre k t s).1
    exact ⟨hNonneg, le_rfl⟩

/-- Key lower-level optimality preservation lemma (Appendix A): if `da` is day-ahead optimal under
nonnegative bidding prices `price` and quantities `qty`, then the collapsed single-segment dispatch
`singleSegCollapseDA da` is day-ahead optimal under zero bidding price and offered quantities
`singleSegCollapseQty da`. -/
theorem isDayAheadOptimal_zero_singleSegCollapseDA
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price qty : Vre → Fin T → Fin S → ℝ} {da : DayAheadDispatch Bus Gen Vre T S}
    (hPriceNonneg : ∀ k t s, 0 ≤ price k t s)
    (hOpt : IsDayAheadOptimal M price qty da) :
    IsDayAheadOptimal M 0 (fun k t _ ↦ singleSegCollapseQty da k t)
      (singleSegCollapseDA da) := by
  classical
  rw [isDayAheadOptimal_iff] at hOpt ⊢
  refine ⟨isDayAheadFeasible_singleSegCollapseDA M hOpt.1, fun da' hDA' ↦ ?_⟩
  have hFeas := (isDayAheadFeasible_iff M qty da).mp hOpt.1
  have hFeas' :=
    (isDayAheadFeasible_iff M (fun k t _ ↦ singleSegCollapseQty da k t) da').mp hDA'
  have hScaleExists : ∀ k t, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      c * singleSegCollapseQty da k t = da'.vrePower k t 0 := by
    intro k t
    by_cases hZero : singleSegCollapseQty da k t = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [hZero, mul_zero]
      have hPrimeBounds := hFeas'.2.2.1 k t 0
      rw [hZero] at hPrimeBounds
      exact (le_antisymm hPrimeBounds.2 hPrimeBounds.1).symm
    · have hTotNonneg : 0 ≤ singleSegCollapseQty da k t :=
        Finset.sum_nonneg fun s' _ ↦ (hFeas.2.2.1 k t s').1
      have hTotPos : 0 < singleSegCollapseQty da k t := lt_of_le_of_ne hTotNonneg (Ne.symm hZero)
      have hPrimeBounds := hFeas'.2.2.1 k t 0
      dsimp at hPrimeBounds
      have hPrimeNonneg : 0 ≤ da'.vrePower k t 0 := hPrimeBounds.1
      exact ⟨da'.vrePower k t 0 / singleSegCollapseQty da k t, by positivity,
        (div_le_one hTotPos).mpr hPrimeBounds.2, div_mul_cancel₀ _ hZero⟩
  let coeff : Vre → Fin T → ℝ := fun k t ↦ Classical.choose (hScaleExists k t)
  have hCoeffSpec : ∀ k t, 0 ≤ coeff k t ∧ coeff k t ≤ 1 ∧
      coeff k t * singleSegCollapseQty da k t = da'.vrePower k t 0 :=
    fun k t ↦ Classical.choose_spec (hScaleExists k t)
  let scaleVre : Vre → Fin T → Fin S → ℝ := fun k t s ↦ coeff k t * da.vrePower k t s
  have hScaleBounds : ∀ k t s, 0 ≤ scaleVre k t s ∧ scaleVre k t s ≤ da.vrePower k t s := by
    intro k t s
    have hVreNonneg : 0 ≤ da.vrePower k t s := (hFeas.2.2.1 k t s).1
    have hc := hCoeffSpec k t
    refine ⟨mul_nonneg hc.1 hVreNonneg, ?_⟩
    calc
      coeff k t * da.vrePower k t s ≤ 1 * da.vrePower k t s :=
        mul_le_mul_of_nonneg_right hc.2.1 hVreNonneg
      _ = da.vrePower k t s := one_mul _
  have hScaleSum : ∀ k t, ∑ s : Fin S, scaleVre k t s = da'.vrePower k t 0 := by
    intro k t
    dsimp [scaleVre]
    rw [← Finset.mul_sum, ← singleSegCollapseQty_apply]
    exact (hCoeffSpec k t).2.2
  let daTilde : DayAheadDispatch Bus Gen Vre T S :=
    { genPower := da'.genPower
      vrePower := scaleVre
      commit := da'.commit
      startCost := da'.startCost
      angle := da'.angle }
  have hDATilde : IsDayAheadFeasible M qty daTilde := by
    rw [isDayAheadFeasible_iff]
    refine ⟨?_, hFeas'.2.1, ?_, hFeas'.2.2.2.1, hFeas'.2.2.2.2.1,
      hFeas'.2.2.2.2.2.1, hFeas'.2.2.2.2.2.2.1, hFeas'.2.2.2.2.2.2.2.1, hFeas'.2.2.2.2.2.2.2.2⟩
    · intro n t
      have hBal' := hFeas'.1 n t
      have hVreEq :
          (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            ∑ s : Fin S, daTilde.vrePower k t s) =
          (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            ∑ s : Fin 1, da'.vrePower k t s) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simpa [daTilde] using hScaleSum k t
      simpa [daTilde, hVreEq] using hBal'
    · intro k t s
      exact ⟨(hScaleBounds k t s).1, (hScaleBounds k t s).2.trans (hFeas.2.2.1 k t s).2⟩
  have hCostOpt := hOpt.2 daTilde hDATilde
  rw [daBidCost_eq_vre_add_daActualCost, daBidCost_eq_vre_add_daActualCost] at hCostOpt
  have hVreCostLe :
      (∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * daTilde.vrePower k t s) ≤
        ∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * da.vrePower k t s := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun s _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hScaleBounds k t s).2 (hPriceNonneg k t s)
  have hActualLe : daActualCost M da ≤ daActualCost M daTilde := by linarith
  have hEq1 : daActualCost M (singleSegCollapseDA da) = daActualCost M da :=
    daActualCost_congr_nonVre M rfl rfl rfl
  have hEq2 : daActualCost M daTilde = daActualCost M da' :=
    daActualCost_congr_nonVre M rfl rfl rfl
  rw [daBidCost_zero, daBidCost_zero, hEq1, ← hEq2]
  exact hActualLe

end CollapseFeas

section CollapseSystem

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Any fixed-price `BiD`-feasible triple with nonnegative prices projects to a `BiD-q`-feasible
triple with identical expected two-settlement system cost. -/
theorem fixedPriceBiDFeasible_to_biDQ
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price qty : Vre → Fin T → Fin S → ℝ} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hPriceNonneg : ∀ k t s, 0 ≤ price k t s)
    (hFeas : IsFixedPriceBiDFeasible M price qty da rt) :
    IsBiDQFeasible M (singleSegCollapseQty da) (singleSegCollapseDA da) rt ∧
      systemCost M (singleSegCollapseDA da) rt = systemCost M da rt := by
  rw [isFixedPriceBiDFeasible_iff] at hFeas
  rcases hFeas with ⟨_, hCap, hDA, hRT⟩
  have hDAOpt := (isDayAheadOptimal_iff M price qty da).mp hDA
  have hDAFeas := (isDayAheadFeasible_iff M qty da).mp hDAOpt.1
  rw [isBiDQFeasible_iff]
  refine ⟨⟨?_, ?_, isDayAheadOptimal_zero_singleSegCollapseDA M hPriceNonneg hDA, ?_⟩, ?_⟩
  · intro k t
    rw [singleSegCollapseQty_apply]
    exact Finset.sum_nonneg fun s _ ↦ (hDAFeas.2.2.1 k t s).1
  · intro k t
    calc
      singleSegCollapseQty da k t = ∑ s : Fin S, da.vrePower k t s :=
        singleSegCollapseQty_apply da k t
      _ ≤ ∑ s : Fin S, qty k t s := Finset.sum_le_sum fun s _ ↦ (hDAFeas.2.2.1 k t s).2
      _ ≤ (M.vre k).capacity := hCap k t
  · intro ω
    exact (isRealTimeFeasible_congr_nonVre M ω rfl rfl rfl (rt ω)).mpr (hRT ω)
  · rw [systemCost_def, systemCost_def, daActualCost_congr_nonVre M rfl rfl rfl]
    congr 1

/-- Any general `BiD`-feasible triple `(b, da, rt)` projects to a `BiD-q`-feasible triple with
identical expected two-settlement system cost. -/
theorem biDFeasible_to_biDQ
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {b : VreBidCurve Vre T S} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsBiDFeasible M b da rt) :
    IsBiDQFeasible M (singleSegCollapseQty da) (singleSegCollapseDA da) rt ∧
      systemCost M (singleSegCollapseDA da) rt = systemCost M da rt := by
  rw [isBiDFeasible_iff, VreBidCurve.isValid_iff] at hFeas
  rcases hFeas with ⟨⟨hNonneg, _, hQty, hCap⟩, hDA, hRT⟩
  exact fixedPriceBiDFeasible_to_biDQ M hNonneg
    ((isFixedPriceBiDFeasible_iff M b.price b.qty da rt).mpr ⟨hQty, hCap, hDA, hRT⟩)

/-- Every achievable expected system cost of fixed-price `BiD` (with nonnegative prices) lies in
`bidQCostSet M`. -/
theorem fixedPriceBidCostSet_subset_bidQCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ} (hPriceNonneg : ∀ k t s, 0 ≤ price k t s) :
    fixedPriceBidCostSet M price ⊆ bidQCostSet M := by
  rintro z ⟨qty, da, rt, hFeas, rfl⟩
  obtain ⟨hQ, hCost⟩ := fixedPriceBiDFeasible_to_biDQ M hPriceNonneg hFeas
  exact ⟨singleSegCollapseQty da, singleSegCollapseDA da, rt, hQ, hCost.symm⟩

/-- Every achievable expected system cost of general `S`-segment `BiD` lies in `bidQCostSet M`. -/
theorem bidCostSet_subset_bidQCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    bidCostSet M S ⊆ bidQCostSet M := by
  rintro z ⟨b, da, rt, hFeas, rfl⟩
  obtain ⟨hQ, hCost⟩ := biDFeasible_to_biDQ M hFeas
  exact ⟨singleSegCollapseQty da, singleSegCollapseDA da, rt, hQ, hCost.symm⟩

end CollapseSystem

end CollapseToSingle

/-! ### 2. Embedding from Single-Segment BiD-q into Multi-Segment Curves -/

section EmbedFromSingle

/-- Multi-segment offered VRE quantity placing `qty0 k t` on segment `seg k t` and `0` elsewhere. -/
def singleSegEmbedQty (qty0 : Vre → Fin T → ℝ) (seg : Vre → Fin T → Fin S) :
    Vre → Fin T → Fin S → ℝ :=
  fun k t s ↦ if s = seg k t then qty0 k t else 0

/-- Definitional equality for `singleSegEmbedQty`. -/
lemma singleSegEmbedQty_def (qty0 : Vre → Fin T → ℝ) (seg : Vre → Fin T → Fin S) :
    singleSegEmbedQty qty0 seg =
      fun k t s ↦ if s = seg k t then qty0 k t else 0 := rfl

@[simp, grind =]
lemma singleSegEmbedQty_apply (qty0 : Vre → Fin T → ℝ) (seg : Vre → Fin T → Fin S)
    (k : Vre) (t : Fin T) (s : Fin S) :
    singleSegEmbedQty qty0 seg k t s =
      if s = seg k t then qty0 k t else 0 := rfl

/-- Total VRE offered quantity of `singleSegEmbedQty qty0 seg` across segments equals `qty0 k t`. -/
lemma sum_singleSegEmbedQty (qty0 : Vre → Fin T → ℝ) (seg : Vre → Fin T → Fin S)
    (k : Vre) (t : Fin T) :
    ∑ s : Fin S, singleSegEmbedQty qty0 seg k t s = qty0 k t := by
  simp [singleSegEmbedQty_apply]

/-- Multi-segment day-ahead dispatch embedding a single-segment dispatch `da0` into segment
`seg k t` (with `0` VRE dispatch on all other segments). -/
def singleSegEmbedDA (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) : DayAheadDispatch Bus Gen Vre T S where
  genPower := da0.genPower
  vrePower := singleSegEmbedQty (fun k t ↦ da0.vrePower k t 0) seg
  commit := da0.commit
  startCost := da0.startCost
  angle := da0.angle

/-- Definitional equality for `singleSegEmbedDA`. -/
lemma singleSegEmbedDA_def (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) :
    singleSegEmbedDA da0 seg =
      { genPower := da0.genPower
        vrePower := singleSegEmbedQty (fun k t ↦ da0.vrePower k t 0) seg
        commit := da0.commit
        startCost := da0.startCost
        angle := da0.angle } := rfl

@[simp, grind =]
lemma singleSegEmbedDA_genPower (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) :
    (singleSegEmbedDA da0 seg).genPower = da0.genPower := rfl

@[simp, grind =]
lemma singleSegEmbedDA_vrePower (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) (k : Vre) (t : Fin T) (s : Fin S) :
    (singleSegEmbedDA da0 seg).vrePower k t s =
      singleSegEmbedQty (fun k' t' ↦ da0.vrePower k' t' 0) seg k t s := rfl

@[simp, grind =]
lemma singleSegEmbedDA_commit (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) :
    (singleSegEmbedDA da0 seg).commit = da0.commit := rfl

@[simp, grind =]
lemma singleSegEmbedDA_startCost (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) :
    (singleSegEmbedDA da0 seg).startCost = da0.startCost := rfl

@[simp, grind =]
lemma singleSegEmbedDA_angle (da0 : DayAheadDispatch Bus Gen Vre T 1)
    (seg : Vre → Fin T → Fin S) :
    (singleSegEmbedDA da0 seg).angle = da0.angle := rfl

section EmbedFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Embedding a single-segment day-ahead feasible dispatch into segment `seg k t` preserves
day-ahead feasibility. -/
theorem isDayAheadFeasible_singleSegEmbedDA
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {qty0 : Vre → Fin T → ℝ} {da0 : DayAheadDispatch Bus Gen Vre T 1}
    (seg : Vre → Fin T → Fin S)
    (hDA0 : IsDayAheadFeasible M (fun k t _ ↦ qty0 k t) da0) :
    IsDayAheadFeasible M (singleSegEmbedQty qty0 seg) (singleSegEmbedDA da0 seg) := by
  rw [isDayAheadFeasible_iff] at hDA0 ⊢
  rcases hDA0 with ⟨hBal, hLine, hVre, hGen, hCom, hSu1, hSu2, hRampDn, hRampUp⟩
  refine ⟨?_, hLine, ?_, hGen, hCom, hSu1, hSu2, hRampDn, hRampUp⟩
  · intro n t
    simpa using hBal n t
  · intro k t s
    by_cases hs : s = seg k t <;> simp [hs, hVre k t 0]

/-- Embedding a single-segment zero-price day-ahead optimal dispatch into any segment `seg k t`
carrying zero bidding price (`price k t (seg k t) = 0`) preserves day-ahead optimality for any
nonnegative price schedule `price`. -/
theorem isDayAheadOptimal_singleSegEmbedDA
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ} {qty0 : Vre → Fin T → ℝ}
    {da0 : DayAheadDispatch Bus Gen Vre T 1} (seg : Vre → Fin T → Fin S)
    (hPriceNonneg : ∀ k t s, 0 ≤ price k t s)
    (hPriceZero : ∀ k t, price k t (seg k t) = 0)
    (hOpt0 : IsDayAheadOptimal M 0 (fun k t _ ↦ qty0 k t) da0) :
    IsDayAheadOptimal M price (singleSegEmbedQty qty0 seg) (singleSegEmbedDA da0 seg) := by
  rw [isDayAheadOptimal_iff] at hOpt0 ⊢
  refine ⟨isDayAheadFeasible_singleSegEmbedDA M seg hOpt0.1, fun da' hDA' ↦ ?_⟩
  have hFeas' := (isDayAheadFeasible_iff M (singleSegEmbedQty qty0 seg) da').mp hDA'
  let da'0 : DayAheadDispatch Bus Gen Vre T 1 := singleSegCollapseDA da'
  have hDA'0 : IsDayAheadFeasible M (fun k t _ ↦ qty0 k t) da'0 := by
    rw [isDayAheadFeasible_iff]
    refine ⟨?_, hFeas'.2.1, ?_, hFeas'.2.2.2.1, hFeas'.2.2.2.2.1,
      hFeas'.2.2.2.2.2.1, hFeas'.2.2.2.2.2.2.1, hFeas'.2.2.2.2.2.2.2.1, hFeas'.2.2.2.2.2.2.2.2⟩
    · intro n t
      simpa [da'0] using hFeas'.1 n t
    · intro k t _
      have hNonneg' : 0 ≤ da'0.vrePower k t 0 := by
        dsimp [da'0]
        exact Finset.sum_nonneg fun s _ ↦ (hFeas'.2.2.1 k t s).1
      refine ⟨hNonneg', ?_⟩
      dsimp [da'0]
      calc
        ∑ s : Fin S, da'.vrePower k t s
            ≤ ∑ s : Fin S, singleSegEmbedQty qty0 seg k t s :=
          Finset.sum_le_sum fun s _ ↦ (hFeas'.2.2.1 k t s).2
        _ = qty0 k t := sum_singleSegEmbedQty qty0 seg k t
  have hCostOpt := hOpt0.2 da'0 hDA'0
  rw [daBidCost_zero, daBidCost_zero] at hCostOpt
  have hVreEmbedZero :
      (∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S,
        price k t s * (singleSegEmbedDA da0 seg).vrePower k t s) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s = seg k t
    · subst hs
      simp [hPriceZero k t]
    · simp [hs]
  have hVrePrimeNonneg :
      0 ≤ ∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * da'.vrePower k t s :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hPriceNonneg k t s) (hFeas'.2.2.1 k t s).1
  have hEq1 : daActualCost M (singleSegEmbedDA da0 seg) = daActualCost M da0 :=
    daActualCost_congr_nonVre M rfl rfl rfl
  have hEq2 : daActualCost M da'0 = daActualCost M da' :=
    daActualCost_congr_nonVre M rfl rfl rfl
  rw [daBidCost_eq_vre_add_daActualCost, daBidCost_eq_vre_add_daActualCost, hVreEmbedZero,
    zero_add, hEq1]
  linarith

end EmbedFeas

section EmbedSystem

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Any `BiD-q`-feasible triple embeds into fixed-price `BiD` for any nonnegative price schedule
`price` possessing at least one zero-price segment per unit and period, with identical expected
two-settlement system cost. -/
theorem biDQFeasible_to_fixedPriceBiD
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ}
    (hPriceNonneg : ∀ k t s, 0 ≤ price k t s)
    (hPriceZero : ∀ k t, ∃ s : Fin S, price k t s = 0)
    {qty0 : Vre → Fin T → ℝ} {da0 : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsBiDQFeasible M qty0 da0 rt) :
    ∃ (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S),
      IsFixedPriceBiDFeasible M price qty da rt ∧
        systemCost M da rt = systemCost M da0 rt := by
  classical
  rw [isBiDQFeasible_iff] at hFeas
  rcases hFeas with ⟨hNonneg, hCap, hDA0, hRT⟩
  let seg : Vre → Fin T → Fin S := fun k t ↦ Classical.choose (hPriceZero k t)
  have hSegZero : ∀ k t, price k t (seg k t) = 0 :=
    fun k t ↦ Classical.choose_spec (hPriceZero k t)
  refine ⟨singleSegEmbedQty qty0 seg, singleSegEmbedDA da0 seg, ?_, ?_⟩
  · rw [isFixedPriceBiDFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k t s
      by_cases hs : s = seg k t <;> simp [hs, hNonneg k t]
    · intro k t
      rw [sum_singleSegEmbedQty]
      exact hCap k t
    · exact isDayAheadOptimal_singleSegEmbedDA M seg hPriceNonneg hSegZero hDA0
    · intro ω
      exact (isRealTimeFeasible_congr_nonVre M ω rfl rfl rfl (rt ω)).mpr (hRT ω)
  · rw [systemCost_def, systemCost_def, daActualCost_congr_nonVre M rfl rfl rfl]
    congr 1

/-- For any positive number of segments `S` (`[NeZero S]`), every `BiD-q`-feasible triple embeds
into a zero-segment-constrained `BiD`-feasible triple with identical expected two-settlement
system cost. -/
theorem biDQFeasible_to_zeroSegBiD [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {qty0 : Vre → Fin T → ℝ} {da0 : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsBiDQFeasible M qty0 da0 rt) :
    ∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S),
      IsZeroSegBiDFeasible M b da rt ∧
        systemCost M da rt = systemCost M da0 rt := by
  have hZero : ∀ (k : Vre) (t : Fin T), ∃ s : Fin S, (0 : Vre → Fin T → Fin S → ℝ) k t s = 0 :=
    fun _ _ ↦ ⟨0, rfl⟩
  obtain ⟨qty, da, hFixedFeas, hCost⟩ :=
    biDQFeasible_to_fixedPriceBiD M (fun _ _ _ ↦ le_rfl) hZero hFeas
  rw [isFixedPriceBiDFeasible_iff] at hFixedFeas
  rcases hFixedFeas with ⟨hQty, hCap, hDA, hRT⟩
  refine ⟨⟨0, qty⟩, da, ?_, hCost⟩
  rw [isZeroSegBiDFeasible_iff, isBiDFeasible_iff, VreBidCurve.isValid_iff]
  exact ⟨⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, hQty, hCap⟩, hDA, hRT⟩, hZero⟩

end EmbedSystem

end EmbedFromSingle

/-! ### 3. Main Equivalence Theorems (Theorem 1 and Corollary 1) -/

section MainTheorems

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- **Theorem 1 (`\label{prop:same}`, Section 4 & Appendix A) — Cost-Set Equality**: for any
positive number of bidding segments `S` (`[NeZero S]`), the set of achievable expected system
costs of the general multi-segment Problem `BiD` coincides with that of the single-segment
zero-price Problem `BiD-q`. -/
theorem bidCostSet_eq_bidQCostSet [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    bidCostSet M S = bidQCostSet M := by
  refine subset_antisymm (bidCostSet_subset_bidQCostSet M S) ?_
  rintro z ⟨qty0, da0, rt, hFeas, rfl⟩
  obtain ⟨b, da, hZeroFeas, hCost⟩ := biDQFeasible_to_zeroSegBiD (S := S) M hFeas
  rw [isZeroSegBiDFeasible_iff] at hZeroFeas
  exact ⟨b, da, rt, hZeroFeas.1, hCost.symm⟩

/-- **Theorem 1 (`\label{prop:same}`, Section 4 & Appendix A) — Optimal Value Equality**: for any
positive number of bidding segments `S` (`[NeZero S]`), Problem `BiD` and Problem `BiD-q`
achieve the exact same optimal expected system cost: `S^{BiD} = S^{BiD-q}`. -/
theorem bidOptVal_eq_bidQOptVal [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    bidOptVal M S = bidQOptVal M := by
  rw [bidOptVal_def, bidQOptVal_def, bidCostSet_eq_bidQCostSet M]

/-- **Theorem 1 (`\label{prop:same}`, Section 4 & Appendix A) — Attainment Transfer**: for any
positive number of bidding segments `S` (`[NeZero S]`), Problem `BiD` attains its global minimum
if and only if Problem `BiD-q` attains its global minimum. -/
theorem exists_isBiDOptimal_iff_exists_isBiDQOptimal [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    (∃ (b : VreBidCurve Vre T S) (da : DayAheadDispatch Bus Gen Vre T S)
      (rt : Scenario → RealTimeDispatch Bus Gen Vre T), IsBiDOptimal M b da rt) ↔
    (∃ (qty : Vre → Fin T → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
      (rt : Scenario → RealTimeDispatch Bus Gen Vre T), IsBiDQOptimal M qty da rt) := by
  constructor
  · rintro ⟨b, da, rt, hOpt⟩
    rw [isBiDOptimal_iff] at hOpt
    obtain ⟨hQ, hCost⟩ := biDFeasible_to_biDQ M hOpt.1
    refine ⟨singleSegCollapseQty da, singleSegCollapseDA da, rt, ?_⟩
    rw [isBiDQOptimal_iff]
    refine ⟨hQ, fun qty' da' rt' hFeas' ↦ ?_⟩
    obtain ⟨b', da'', hZeroFeas', hCost'⟩ := biDQFeasible_to_zeroSegBiD (S := S) M hFeas'
    rw [isZeroSegBiDFeasible_iff] at hZeroFeas'
    rw [hCost, ← hCost']
    exact hOpt.2 b' da'' rt' hZeroFeas'.1
  · rintro ⟨qty0, da0, rt, hOpt0⟩
    rw [isBiDQOptimal_iff] at hOpt0
    obtain ⟨b, da, hZeroFeas, hCost⟩ := biDQFeasible_to_zeroSegBiD (S := S) M hOpt0.1
    rw [isZeroSegBiDFeasible_iff] at hZeroFeas
    refine ⟨b, da, rt, ?_⟩
    rw [isBiDOptimal_iff]
    refine ⟨hZeroFeas.1, fun b' da' rt' hFeas' ↦ ?_⟩
    obtain ⟨hQ', hCost'⟩ := biDFeasible_to_biDQ M hFeas'
    rw [hCost, ← hCost']
    exact hOpt0.2 (singleSegCollapseQty da') (singleSegCollapseDA da') rt' hQ'

/-- **Corollary 1 (`\label{rem}`, Section 4) — Zero-Segment Curve Cost-Set Equality**: for any
multi-segment curve (`[NeZero S]`, in particular `S ≥ 2`), restricting Problem `BiD` to bidding
curves with at least one zero-price segment yields the exact same achievable cost set as general
Problem `BiD`. -/
theorem zeroSegBidCostSet_eq_bidCostSet [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    zeroSegBidCostSet M S = bidCostSet M S := by
  refine subset_antisymm (zeroSegBidCostSet_subset_bidCostSet M S) ?_
  rw [bidCostSet_eq_bidQCostSet M]
  rintro z ⟨qty0, da0, rt, hFeas, rfl⟩
  obtain ⟨b, da, hZeroFeas, hCost⟩ := biDQFeasible_to_zeroSegBiD (S := S) M hFeas
  exact ⟨b, da, rt, hZeroFeas, hCost.symm⟩

/-- **Corollary 1 (`\label{rem}`, Section 4) — Zero-Segment Curve Optimal Value Equality**: for any
multi-segment curve (`[NeZero S]`, in particular `S ≥ 2`), restricting Problem `BiD` to curves
containing a zero-price segment achieves the exact same optimal expected system cost as general
Problem `BiD`. -/
theorem zeroSegBidOptVal_eq_bidOptVal [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    zeroSegBidOptVal M S = bidOptVal M S := by
  rw [zeroSegBidOptVal_def, bidOptVal_def, zeroSegBidCostSet_eq_bidCostSet M]

/-- **Corollary 1 (`\label{rem}`, Section 4) — Explicit `S ≥ 2` Zero-Segment Variant**: for any
multi-segment curve with `2 ≤ S`, restricting Problem `BiD` to curves containing at least one
zero-price segment achieves `S^{BiD}`. -/
theorem zeroSegBidOptVal_eq_bidOptVal_of_two_le
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (hS : 2 ≤ S) :
    zeroSegBidOptVal M S = bidOptVal M S := by
  have hNe : NeZero S := ⟨by omega⟩
  exact zeroSegBidOptVal_eq_bidOptVal M

/-- **Corollary 1 (`\label{rem}`, Section 4) — Fixed-Price Cost-Set Equality with a Zero
Segment**: given any nonnegative nondecreasing bidding price schedule `price` in which every VRE
unit and period has at least one zero-price segment, fixed-price `BiD` has the exact same
achievable cost set as general Problem `BiD`. -/
theorem fixedPriceBidCostSet_eq_bidCostSet_of_exists_zero_price [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ}
    (hNonneg : ∀ k t s, 0 ≤ price k t s) (hMono : ∀ k t, Monotone (price k t))
    (hZero : ∀ k t, ∃ s : Fin S, price k t s = 0) :
    fixedPriceBidCostSet M price = bidCostSet M S := by
  refine subset_antisymm (fixedPriceBidCostSet_subset_bidCostSet M hNonneg hMono) ?_
  rw [bidCostSet_eq_bidQCostSet M]
  rintro z ⟨qty0, da0, rt, hFeas, rfl⟩
  obtain ⟨qty, da, hFixedFeas, hCost⟩ := biDQFeasible_to_fixedPriceBiD M hNonneg hZero hFeas
  exact ⟨qty, da, rt, hFixedFeas, hCost.symm⟩

/-- **Corollary 1 (`\label{rem}`, Section 4) — Fixed-Price Optimal Value Equality with a Zero
Segment**: for any multi-segment curve (`[NeZero S]`, in particular `S ≥ 2`) with given nonnegative
nondecreasing segment prices containing at least one zero-price segment per unit and period,
fixed-price `BiD` achieves the exact same optimal expected system cost `S^{BiD}`. -/
theorem fixedPriceBidOptVal_eq_bidOptVal_of_exists_zero_price [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ}
    (hNonneg : ∀ k t s, 0 ≤ price k t s) (hMono : ∀ k t, Monotone (price k t))
    (hZero : ∀ k t, ∃ s : Fin S, price k t s = 0) :
    fixedPriceBidOptVal M price = bidOptVal M S := by
  rw [fixedPriceBidOptVal_def, bidOptVal_def,
    fixedPriceBidCostSet_eq_bidCostSet_of_exists_zero_price M hNonneg hMono hZero]

/-- **Corollary 1 (`\label{rem}`, Section 4) — Explicit `S ≥ 2` Fixed-Price Zero-Segment
Variant**: for `2 ≤ S` and given nonnegative nondecreasing segment prices with at least one
zero-price segment per unit and period, fixed-price `BiD` achieves `S^{BiD}`. -/
theorem fixedPriceBidOptVal_eq_bidOptVal_of_two_le_of_exists_zero_price
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (hS : 2 ≤ S)
    {price : Vre → Fin T → Fin S → ℝ}
    (hNonneg : ∀ k t s, 0 ≤ price k t s) (hMono : ∀ k t, Monotone (price k t))
    (hZero : ∀ k t, ∃ s : Fin S, price k t s = 0) :
    fixedPriceBidOptVal M price = bidOptVal M S := by
  have hNe : NeZero S := ⟨by omega⟩
  exact fixedPriceBidOptVal_eq_bidOptVal_of_exists_zero_price M hNonneg hMono hZero

/-- **Corollary 1 (`\label{rem}`, Section 4) — First-Segment Zero Price**: for any nonnegative
nondecreasing segment price schedule whose first segment (`s = 0`) has price `0` (as in Section 5.5
where `0 = C_1^W < C_2^W < ... < C_S^W`), fixed-price `BiD` achieves `S^{BiD}`. -/
theorem fixedPriceBidOptVal_eq_bidOptVal_of_zero_first_seg [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ}
    (hNonneg : ∀ k t s, 0 ≤ price k t s) (hMono : ∀ k t, Monotone (price k t))
    (hFirstZero : ∀ k t, price k t 0 = 0) :
    fixedPriceBidOptVal M price = bidOptVal M S :=
  fixedPriceBidOptVal_eq_bidOptVal_of_exists_zero_price M hNonneg hMono
    (fun k t ↦ ⟨0, hFirstZero k t⟩)

/-- For any nonnegative price schedule `price` (even without monotonicity), `bidOptVal M S`
lower-bounds `fixedPriceBidOptVal M price`. -/
theorem bidOptVal_le_fixedPriceBidOptVal_of_nonneg [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price : Vre → Fin T → Fin S → ℝ} (hNonneg : ∀ k t s, 0 ≤ price k t s)
    (hNe : (fixedPriceBidCostSet M price).Nonempty)
    (hBdd : BddBelow (bidCostSet M S)) :
    bidOptVal M S ≤ fixedPriceBidOptVal M price := by
  rw [bidOptVal_def, fixedPriceBidOptVal_def]
  have hSub : fixedPriceBidCostSet M price ⊆ bidCostSet M S :=
    (fixedPriceBidCostSet_subset_bidQCostSet M hNonneg).trans
      (bidCostSet_eq_bidQCostSet (S := S) M).symm.subset
  exact csInf_le_csInf hBdd hNe hSub

end MainTheorems

end Papers.arxiv_2501_18732
