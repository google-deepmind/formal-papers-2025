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

public import Papers.arxiv_2501_18732.McCormickRelaxation
public import Papers.arxiv_2501_18732.Witnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict Benchmark Separation and McCormick LP Witnesses (`arXiv:2501.18732v2`)

Completes the intended-domain witness and strict separation suite on `sampleTwoBusMarket`:

- **Myopic Expected-Forecast Bidding (`MyD`)**: `mydOptVal sampleTwoBusMarket = 220` (offering
  expected forecast `5 MW` at zero price).
- **Excessive Fixed Bidding Price (`BiD(20)`)**:
  `fixedPriceBidOptVal (S := S) sampleTwoBusMarket (fun _ _ _ ↦ 20) = 240` (nonzero bidding price
  above conventional marginal cost prices VRE out of the DAM, illustrating the Section 4 remark).
- **Strict Separation Chain (`sampleTwoBusMarket_strict_separation`)**:
  `160 = S^{StD} < 200 = S^{BiD} = S^{BiD-q} < 220 = S^{MyD} < 240 = S^{BiD}(20)`.
- **Strong-Duality and McCormick LP Relaxation Witness (`sampleTwoBusMarket_mcCormick_witness`)**:
  explicit primal-dual-McCormick witness on `sampleTwoBusMarket` inhabiting
  `IsBiDMcCormickFeasible` and `fixedPriceBidCostSetBounded`.

## Main declarations

- `Papers.arxiv_2501_18732.sampleTwoBusMarket_mydOptVal`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_highPriceBidOptVal`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_strict_separation`,
  `Papers.arxiv_2501_18732.sampleDualLowPrice`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_mcCormick_witness`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 4 (`\label{rem}` and prose remark): strict suboptimality `200 < 240` under high
    nonzero bidding prices.
  - Section 5.1: explicit `DayAheadDual` and
    `IsBiDMcCormickFeasible` witness.
  - Section 5.3: strict benchmark separation `S^{StD} = 160 < S^{BiD} = 200 < S^{MyD} = 220`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

/-! ### 1. Myopic Dispatch and High-Price Suboptimality Witnesses -/

section SeparationWitnesses

private noncomputable def mydWitnessDA : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 1 where
  genPower := fun i _ ↦ if i = 0 then 5 else 0
  vrePower := fun _ _ _ ↦ 5
  commit := fun i _ ↦ if i = 0 then 1 / 2 else 0
  startCost := fun _ _ ↦ 0
  angle := fun n _ ↦ if n = 0 then 5 else 0

private noncomputable def mydWitnessRT : Fin 2 → RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2
  | 0 =>
      { upRedispatch := fun _ _ ↦ 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun i _ ↦ if i = 0 then 1 / 2 else 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 5
        loadShed := fun _ _ ↦ 0
        angle := fun n _ ↦ if n = 0 then 5 else 0 }
  | 1 =>
      { upRedispatch := fun i _ ↦ if i = 1 then 5 else 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun _ _ ↦ 1 / 2
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 0
        loadShed := fun _ _ ↦ 0
        angle := fun n _ ↦ if n = 0 then 5 else 0 }

private lemma mydWitness_isMyDFeasible :
    IsMyDFeasible sampleTwoBusMarket mydWitnessDA mydWitnessRT := by
  rw [isMyDFeasible_iff]
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [isDayAheadOptimal_iff]
    refine ⟨?_, fun da' hda' ↦ ?_⟩
    · rw [isDayAheadFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun k t _ ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_, fun i t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;>
          · simp only [mydWitnessDA, sampleTwoBusMarket_def]
            norm_num
      · fin_cases e <;> norm_num [mydWitnessDA, sampleTwoBusMarket_def]
      · rcases Subsingleton.elim k 0 with rfl
        rw [sampleTwoBusMarket_expectedVreForecast t]
        norm_num [mydWitnessDA]
      · fin_cases i <;>
          norm_num [mydWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> norm_num [mydWitnessDA]
      · fin_cases i <;>
          norm_num [mydWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> fin_cases t <;>
          norm_num [mydWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> fin_cases t <;>
          norm_num [mydWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    · have hCostM : daBidCost sampleTwoBusMarket 0 mydWitnessDA = 120 := by
        simp [daActualCost_def, mydWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
          sampleFastGen_def]
        norm_num
      have hF' := (isDayAheadFeasible_iff sampleTwoBusMarket
        (fun k t _ ↦ expectedVreForecast sampleTwoBusMarket k t) da').mp hda'
      have hV0 : da'.vrePower 0 0 0 ≤ 5 := by
        have h := (hF'.2.2.1 0 0 0).2
        rwa [sampleTwoBusMarket_expectedVreForecast] at h
      have hV1 : da'.vrePower 0 1 0 ≤ 5 := by
        have h := (hF'.2.2.1 0 1 0).2
        rwa [sampleTwoBusMarket_expectedVreForecast] at h
      have hL0 := sampleTwoBusMarket_daActualCost_ge hda' 0
      have hL1 := sampleTwoBusMarket_daActualCost_ge hda' 1
      rw [hCostM, daBidCost_zero, daActualCost_def]
      simp only [Fin.sum_univ_two, sampleTwoBusMarket_def, sampleSlowGen_def,
        sampleFastGen_def] at hL0 hL1 ⊢
      simp only [Fin.sum_univ_one] at hL0 hL1
      norm_num at hL0 hL1 ⊢
      linarith
  · fin_cases ω
    · rw [isRealTimeFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i t ↦ ?_, fun i t ↦ ?_,
        fun _ _ ↦ by norm_num [mydWitnessRT, sampleTwoBusMarket_def], fun n t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;> simp [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def]
      · fin_cases e <;> norm_num [mydWitnessRT, sampleTwoBusMarket_def]
      · fin_cases i <;> simp [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def,
          sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> norm_num [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def,
          sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> norm_num [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def,
          sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> fin_cases t <;>
          norm_num [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def, sampleSlowGen_def,
            sampleFastGen_def]
      · fin_cases i <;> norm_num [mydWitnessRT]
      · fin_cases n <;> norm_num [mydWitnessRT, sampleTwoBusMarket_def]
    · rw [isRealTimeFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i t ↦ ?_, fun i t ↦ ?_,
        fun _ _ ↦ by norm_num [mydWitnessRT, sampleTwoBusMarket_def], fun n t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;>
          · simp only [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def]
            norm_num
      · fin_cases e <;> norm_num [mydWitnessRT, sampleTwoBusMarket_def]
      · fin_cases i <;>
          · simp only [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def, sampleSlowGen_def,
              sampleFastGen_def]
            norm_num
      · fin_cases i <;> norm_num [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def,
          sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> norm_num [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def,
          sampleSlowGen_def, sampleFastGen_def]
      · fin_cases i <;> fin_cases t <;>
          norm_num [mydWitnessDA, mydWitnessRT, sampleTwoBusMarket_def, sampleSlowGen_def,
            sampleFastGen_def]
      · fin_cases i <;> norm_num [mydWitnessRT]
      · fin_cases n <;> norm_num [mydWitnessRT, sampleTwoBusMarket_def]

private lemma mydWitness_systemCost :
    systemCost sampleTwoBusMarket mydWitnessDA mydWitnessRT = 220 := by
  rw [systemCost_def]
  simp [daActualCost_def, rtRedispatchCost_def, mydWitnessDA, mydWitnessRT,
    sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
  norm_num

/-- Exact Myopic Dispatch optimal expected system cost `S^{MyD} = 220` on `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_mydOptVal :
    mydOptVal sampleTwoBusMarket = 220 := by
  have hLeast : IsLeast (mydCostSet sampleTwoBusMarket) 220 :=
    ⟨⟨mydWitnessDA, mydWitnessRT, mydWitness_isMyDFeasible, mydWitness_systemCost.symm⟩, by
      rintro z ⟨da, rt, hFeas, rfl⟩
      have hF := (isDayAheadFeasible_iff sampleTwoBusMarket
        (fun k t _ ↦ expectedVreForecast sampleTwoBusMarket k t) da).mp hFeas.1.1
      have hV0 : da.vrePower 0 0 0 ≤ 5 := by
        have h := (hF.2.2.1 0 0 0).2
        rwa [sampleTwoBusMarket_expectedVreForecast] at h
      have hV1 : da.vrePower 0 1 0 ≤ 5 := by
        have h := (hF.2.2.1 0 1 0).2
        rwa [sampleTwoBusMarket_expectedVreForecast] at h
      have hLow := sampleTwoBusMarket_optDA_systemCost_ge hFeas.1 hFeas.2
      simp only [Fin.sum_univ_one] at hLow
      linarith⟩
  rw [mydOptVal_def, mydCostSet_def]
  exact hLeast.csInf_eq

private def highPriceWitnessDA (S : ℕ) : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S where
  genPower := fun i _ ↦ if i = 0 then 10 else 0
  vrePower := fun _ _ _ ↦ 0
  commit := fun i _ ↦ if i = 0 then 1 else 0
  startCost := fun _ _ ↦ 0
  angle := fun n _ ↦ if n = 0 then 10 else 0

private def highPriceWitnessRT : Fin 2 → RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2
  | 0 =>
      { upRedispatch := fun _ _ ↦ 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun i _ ↦ if i = 0 then 1 else 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 10
        loadShed := fun _ _ ↦ 0
        angle := fun n _ ↦ if n = 0 then 10 else 0 }
  | 1 =>
      { upRedispatch := fun _ _ ↦ 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun i _ ↦ if i = 0 then 1 else 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 0
        loadShed := fun _ _ ↦ 0
        angle := fun n _ ↦ if n = 0 then 10 else 0 }

private lemma highPriceWitnessDA_isDayAheadOptimal (S : ℕ) :
    IsDayAheadOptimal sampleTwoBusMarket (fun _ _ _ ↦ 20) (fun _ _ _ ↦ 0)
      (highPriceWitnessDA S) := by
  rw [isDayAheadOptimal_iff]
  refine ⟨?_, fun da' hda' ↦ ?_⟩
  · rw [isDayAheadFeasible_iff]
    refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun _ _ _ ↦ by norm_num [highPriceWitnessDA],
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun _ _ ↦ le_rfl,
      fun i t ↦ ?_, fun i t ↦ ?_⟩
    · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
      fin_cases n <;> simp [highPriceWitnessDA, sampleTwoBusMarket_def]
    · fin_cases e <;> norm_num [highPriceWitnessDA, sampleTwoBusMarket_def]
    · fin_cases i <;>
        norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessDA]
    · fin_cases i <;>
        norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> fin_cases t <;>
        norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> fin_cases t <;>
        norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
  · have hCost0 : daActualCost sampleTwoBusMarket (highPriceWitnessDA S) = 240 := by
      simp [daActualCost_def, highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
        sampleFastGen_def]
      norm_num
    have hVre0 :
        (∑ t : Fin 2, ∑ k : Fin 1, ∑ s : Fin S,
          (20 : ℝ) * (highPriceWitnessDA S).vrePower k t s) = 0 := by
      simp [highPriceWitnessDA]
    have hF' := (isDayAheadFeasible_iff sampleTwoBusMarket (fun _ _ _ ↦ (0 : ℝ)) da').mp hda'
    have hVZero : ∀ t : Fin 2, ∑ s : Fin S, da'.vrePower 0 t s = 0 := fun t ↦
      Finset.sum_eq_zero fun s _ ↦ le_antisymm (hF'.2.2.1 0 t s).2 (hF'.2.2.1 0 t s).1
    have hL0 := sampleTwoBusMarket_daActualCost_ge hda' 0
    have hL1 := sampleTwoBusMarket_daActualCost_ge hda' 1
    rw [hVZero 0] at hL0
    rw [hVZero 1] at hL1
    have hVreNonneg :
        0 ≤ ∑ t : Fin 2, ∑ k : Fin 1, ∑ s : Fin S, (20 : ℝ) * da'.vrePower k t s :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (by norm_num) (hF'.2.2.1 k t s).1
    rw [daBidCost_eq_vre_add_daActualCost, daBidCost_eq_vre_add_daActualCost, hVre0, hCost0,
      daActualCost_def]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def] at hL0 hL1 hVreNonneg ⊢
    norm_num at hL0 hL1 ⊢
    linarith

private lemma highPriceWitness_isFixedPriceBiDFeasible (S : ℕ) :
    IsFixedPriceBiDFeasible sampleTwoBusMarket (fun _ _ _ ↦ 20) (fun _ _ _ ↦ 0)
      (highPriceWitnessDA S) highPriceWitnessRT := by
  refine ⟨fun _ _ _ ↦ le_rfl,
    fun _ _ ↦ by norm_num [sampleTwoBusMarket_def, sampleVreUnit_def],
    highPriceWitnessDA_isDayAheadOptimal S, fun ω ↦ ?_⟩
  fin_cases ω
  · rw [isRealTimeFeasible_iff]
    refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_,
      fun _ _ ↦ by norm_num [highPriceWitnessRT, sampleTwoBusMarket_def], fun n t ↦ ?_⟩
    · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
      fin_cases n <;> simp [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def]
    · fin_cases e <;> norm_num [highPriceWitnessRT, sampleTwoBusMarket_def]
    · fin_cases i <;> simp [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def,
        sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def,
        sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def,
        sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> fin_cases t <;> norm_num [highPriceWitnessDA, highPriceWitnessRT,
        sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessRT]
    · fin_cases n <;> norm_num [highPriceWitnessRT, sampleTwoBusMarket_def]
  · rw [isRealTimeFeasible_iff]
    refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_,
      fun _ _ ↦ by norm_num [highPriceWitnessRT, sampleTwoBusMarket_def], fun n t ↦ ?_⟩
    · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
      fin_cases n <;> simp [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def]
    · fin_cases e <;> norm_num [highPriceWitnessRT, sampleTwoBusMarket_def]
    · fin_cases i <;> simp [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def,
        sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def,
        sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessDA, highPriceWitnessRT, sampleTwoBusMarket_def,
        sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> fin_cases t <;> norm_num [highPriceWitnessDA, highPriceWitnessRT,
        sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    · fin_cases i <;> norm_num [highPriceWitnessRT]
    · fin_cases n <;> norm_num [highPriceWitnessRT, sampleTwoBusMarket_def]

private lemma highPriceWitness_systemCost (S : ℕ) :
    systemCost sampleTwoBusMarket (highPriceWitnessDA S) highPriceWitnessRT = 240 := by
  rw [systemCost_def]
  simp [daActualCost_def, rtRedispatchCost_def, highPriceWitnessDA,
    highPriceWitnessRT, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
  norm_num

/-- Exact fixed high-price (`20 $/MWh`) Bilevel Bidding optimal expected system cost
`S^{BiD}(20) = 240` on `sampleTwoBusMarket`, illustrating the Section 4 remark that nonzero
bidding prices can strictly degrade system cost (`200 < 240`). -/
theorem sampleTwoBusMarket_highPriceBidOptVal (S : ℕ) :
    fixedPriceBidOptVal (S := S) sampleTwoBusMarket (fun _ _ _ ↦ (20 : ℝ)) = 240 := by
  have hLeast :
      IsLeast (fixedPriceBidCostSet (S := S) sampleTwoBusMarket (fun _ _ _ ↦ (20 : ℝ))) 240 :=
    ⟨⟨fun _ _ _ ↦ 0, highPriceWitnessDA S, highPriceWitnessRT,
      highPriceWitness_isFixedPriceBiDFeasible S, (highPriceWitness_systemCost S).symm⟩, by
        rintro z ⟨qty, da, rt, ⟨_, _, hDAOpt, hRT⟩, rfl⟩
        have hF := (isDayAheadFeasible_iff sampleTwoBusMarket qty da).mp hDAOpt.1
        have hCmpFeas : IsDayAheadFeasible sampleTwoBusMarket qty (highPriceWitnessDA S) := by
          rw [isDayAheadFeasible_iff]
          refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun k t s ↦ ⟨le_rfl, ?_⟩, fun i t ↦ ?_,
            fun i t ↦ ?_, fun i t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_, fun i t ↦ ?_⟩
          · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre,
              sampleTwoBusMarket_dcNetFlow]
            fin_cases n <;> simp [highPriceWitnessDA, sampleTwoBusMarket_def]
          · fin_cases e <;> norm_num [highPriceWitnessDA, sampleTwoBusMarket_def]
          · simpa [highPriceWitnessDA] using (hF.2.2.1 k t s).1.trans (hF.2.2.1 k t s).2
          · fin_cases i <;>
              norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
                sampleFastGen_def]
          · fin_cases i <;> norm_num [highPriceWitnessDA]
          · fin_cases i <;>
              norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
                sampleFastGen_def]
          · fin_cases i <;> fin_cases t <;>
              norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
                sampleFastGen_def]
          · fin_cases i <;> fin_cases t <;>
              norm_num [highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
                sampleFastGen_def]
        have hBidLe := hDAOpt.2 (highPriceWitnessDA S) hCmpFeas
        have hCmpAct : daActualCost sampleTwoBusMarket (highPriceWitnessDA S) = 240 := by
          simp [daActualCost_def, highPriceWitnessDA, sampleTwoBusMarket_def, sampleSlowGen_def,
            sampleFastGen_def]
          norm_num
        have hCmpVre :
            (∑ t : Fin 2, ∑ k : Fin 1, ∑ s : Fin S,
              (20 : ℝ) * (highPriceWitnessDA S).vrePower k t s) = 0 := by
          simp [highPriceWitnessDA]
        obtain ⟨_, _, hDA⟩ := sampleTwoBusMarket_da_opt_characterization hDAOpt
        have hVreSum :
            (∑ t : Fin 2, ∑ k : Fin 1, ∑ s : Fin S, (20 : ℝ) * da.vrePower k t s) =
              20 * ((∑ s : Fin S, da.vrePower 0 0 s) + (∑ s : Fin S, da.vrePower 0 1 s)) := by
          simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, ← Finset.mul_sum]
        have hV0Nonneg : 0 ≤ ∑ s : Fin S, da.vrePower 0 0 s :=
          Finset.sum_nonneg fun s _ ↦ (hF.2.2.1 0 0 s).1
        have hV1Nonneg : 0 ≤ ∑ s : Fin S, da.vrePower 0 1 s :=
          Finset.sum_nonneg fun s _ ↦ (hF.2.2.1 0 1 s).1
        rw [daBidCost_eq_vre_add_daActualCost, daBidCost_eq_vre_add_daActualCost,
          hCmpVre, hCmpAct, hVreSum, hDA] at hBidLe
        linarith [sampleTwoBusMarket_optDA_systemCost_ge hDAOpt hRT]⟩
  rw [fixedPriceBidOptVal_def]
  exact hLeast.csInf_eq

/-- Strict separation chain on `sampleTwoBusMarket`:
`160 = S^{StD} < 200 = S^{BiD} = S^{BiD-q} < 220 = S^{MyD} < 240 = S^{BiD}(20)`. -/
theorem sampleTwoBusMarket_strict_separation :
    stdOptVal sampleTwoBusMarket 2 < bidOptVal sampleTwoBusMarket 2 ∧
      bidOptVal sampleTwoBusMarket 2 = bidQOptVal sampleTwoBusMarket ∧
      bidOptVal sampleTwoBusMarket 2 < mydOptVal sampleTwoBusMarket ∧
      mydOptVal sampleTwoBusMarket <
        fixedPriceBidOptVal (S := 2) sampleTwoBusMarket (fun _ _ _ ↦ (20 : ℝ)) := by
  rw [sampleTwoBusMarket_stdOptVal 2, sampleTwoBusMarket_bidOptVal 2,
    sampleTwoBusMarket_bidQOptVal, sampleTwoBusMarket_mydOptVal,
    sampleTwoBusMarket_highPriceBidOptVal 2]
  norm_num

end SeparationWitnesses

/-! ### 2. Dual and McCormick LP Relaxation Witness -/

section McCormickWitness

/-- Dual LP multiplier witness at bidding price `5 $/MWh` on `sampleTwoBusMarket`. -/
def sampleDualLowPrice : DayAheadDual (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 1 where
  balPos := fun _ _ ↦ 12
  balNeg := fun _ _ ↦ 0
  lineLo := fun _ _ ↦ 0
  lineHi := fun _ _ ↦ 0
  vreLo := fun _ _ _ ↦ 0
  vreHi := fun _ _ _ ↦ 7
  genLo := fun i _ ↦ if i = 0 then 0 else 88
  genHi := fun i _ ↦ if i = 0 then 2 else 0
  comLo := fun _ _ ↦ 0
  comHi := fun _ _ ↦ 0
  start1 := fun _ _ ↦ 1
  start2 := fun _ _ ↦ 0
  rampDn := fun _ _ ↦ 0
  rampUp := fun _ _ ↦ 0

private lemma sampleDualLowPrice_isDayAheadDualFeasible :
    IsDayAheadDualFeasible sampleTwoBusMarket (fun _ _ _ ↦ 5) sampleDualLowPrice := by
  rw [isDayAheadDualFeasible_def]
  refine ⟨⟨fun _ _ ↦ by norm_num [sampleDualLowPrice], fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
    fun _ _ _ ↦ by norm_num [sampleDualLowPrice],
    fun i _ ↦ by fin_cases i <;> norm_num [sampleDualLowPrice],
    fun i _ ↦ by fin_cases i <;> norm_num [sampleDualLowPrice],
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ by norm_num [sampleDualLowPrice], fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩,
  fun i t ↦ ?_, fun _ _ _ ↦ by
      norm_num [sampleDualLowPrice, sampleTwoBusMarket_def, sampleVreUnit_def],
    fun i t ↦ ?_, fun _ _ ↦ by norm_num [sampleDualLowPrice], fun n t ↦ ?_⟩
  · fin_cases i <;> fin_cases t <;>
      norm_num [sampleDualLowPrice, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
  · fin_cases i <;> fin_cases t <;>
      norm_num [sampleDualLowPrice, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
  · rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases n <;>
      · simp only [damLineDualWeight_def, sampleDualLowPrice, sampleTwoBusMarket_def]
        norm_num

private lemma sampleDualLowPrice_obj :
    daDualObj sampleTwoBusMarket (fun _ _ _ ↦ 10) sampleDualLowPrice = 100 := by
  rw [daDualObj_eq_fixed_sub_vre]
  simp [daDualFixedObj_def, sampleDualLowPrice, sampleTwoBusMarket_def, sampleSlowGen_def,
    sampleFastGen_def]
  norm_num

/-- Non-degenerate McCormick LP relaxation and strong-duality witness on `sampleTwoBusMarket`
with fixed bidding price `5 $/MWh`, dual upper bound `lamMax = 10`, offered VRE quantity
`10 MW`, dual VRE upper multiplier `7`, and exact bilinear McCormick variable `w = 70`. -/
theorem sampleTwoBusMarket_mcCormick_witness :
    IsBiDMcCormickFeasible sampleTwoBusMarket (fun _ _ _ ↦ 5) (fun _ _ _ ↦ 10)
      (fun _ _ _ ↦ 10) (bidWitnessDA 1) sampleDualLowPrice (fun _ _ _ ↦ 70) bidWitnessRT ∧
      200 ∈ fixedPriceBidCostSetBounded (S := 1) sampleTwoBusMarket
        (fun _ _ _ ↦ 5) (fun _ _ _ ↦ 10) := by
  have hDAOpt : IsDayAheadOptimal sampleTwoBusMarket (fun _ _ _ ↦ 5) (fun _ _ _ ↦ 10)
      (bidWitnessDA 1) := by
    have h := bidWitnessDA_isDayAheadOptimal 1 (fun _ _ _ ↦ 5)
      (fun _ _ _ ↦ by norm_num) (fun _ ↦ by norm_num)
    have hQty : (fun (_ : Fin 1) (_ : Fin 2) (s : Fin 1) ↦ if s = 0 then (10 : ℝ) else 0) =
        fun _ _ _ ↦ 10 := by
      ext k t s
      fin_cases s
      rfl
    rwa [hQty] at h
  have hFeas : IsFixedPriceBiDFeasible sampleTwoBusMarket (fun _ _ _ ↦ 5) (fun _ _ _ ↦ 10)
      (bidWitnessDA 1) bidWitnessRT :=
    ⟨fun _ _ _ ↦ by norm_num,
      fun _ _ ↦ by norm_num [sampleTwoBusMarket_def, sampleVreUnit_def],
      hDAOpt, (bidWitness_isBiDFeasible 1).2.2⟩
  have hBidCost : daBidCost sampleTwoBusMarket (fun _ _ _ ↦ 5) (bidWitnessDA 1) = 100 := by
    rw [daBidCost_def]
    simp [bidWitnessDA_def, sampleTwoBusMarket_def, sampleSlowGen_def, sampleFastGen_def]
    norm_num
  have hGap : daDualObj sampleTwoBusMarket (fun _ _ _ ↦ 10) sampleDualLowPrice =
      daBidCost sampleTwoBusMarket (fun _ _ _ ↦ 5) (bidWitnessDA 1) := by
    rw [sampleDualLowPrice_obj, hBidCost]
  have hLamMax : ∀ k t s, sampleDualLowPrice.vreHi k t s ≤ (10 : ℝ) := by
    intro _ _ _
    norm_num [sampleDualLowPrice]
  have hMC := fixedPriceBiDFeasible_to_biDMcCormickFeasible sampleTwoBusMarket
    hFeas sampleDualLowPrice_isDayAheadDualFeasible hGap hLamMax
  have hWFun : (fun k t s ↦ (10 : ℝ) * sampleDualLowPrice.vreHi k t s) =
      fun _ _ _ ↦ (70 : ℝ) := by
    ext k t s
    norm_num [sampleDualLowPrice]
  rw [hWFun] at hMC
  refine ⟨hMC, fun _ _ _ ↦ 10, bidWitnessDA 1, sampleDualLowPrice, bidWitnessRT,
    hFeas, sampleDualLowPrice_isDayAheadDualFeasible, hGap, hLamMax, ?_⟩
  simpa using (bidWitness_systemCost 1).symm

end McCormickWitness

end Papers.arxiv_2501_18732
