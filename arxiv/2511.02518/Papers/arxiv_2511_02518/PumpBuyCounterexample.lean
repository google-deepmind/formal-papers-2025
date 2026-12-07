module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.WellPosednessUpperBound

/-!
# Gapped Order Book and Pump-Buy Strategy Carrier for Proposition A.3 Counterexample

Constructs the admissible gapped order book `(gapDensityBid, gapDensityAsk)` (`U_B = 1 / 100`,
`U_A = 1`, `Φ_B(U_B) = 1`, `Φ_A(+∞) = 1 / 2`) and deterministic strictly-increasing `M`-buy
impulse family `pumpBuyStrategy Ω M` (`0 < buyTimes j = (j + 1) / (2 * M)`,
`buySizes j = 1 / (4 * M²)`), proving:

- `isAdmissibleOrderBook_gapDensity`, `totalLiquidityAsk_gapDensityAsk`,
  `half_le_invLiquidityAsk_gapDensityAsk`;
- `isAdmissibleStrategy_pumpBuyStrategy`, `pumpBuyStrategy_underlyingInventoryProcess_bounds`;
- `pumpControlledSystem` (`IsControlledMarketSystem` and `IsOptionFlowIntegrable` on
  `coupledState*` with `η = 1` and exogenous Poisson arrivals `N` driving `(P, D, S)`);
- `pump_state_pathwise_lower_bound` (`coupledStateJP_ge_sub` lower-bounding `P_u(ω)` by
  `2 + (M + 1) / 4 - (1 / 200) * N u ω`).

Used in `Papers/arxiv-2511.02518/WellPosednessCounterexample.lean` to prove
`exists_unbounded_reducedObjective_on_admissible` (`reducedObjective → +∞`, `fullValueFun → +∞`).

## Source correspondence

- `\label{DEF:admissible_strategies}`, `\label{PROP:market_making_upper_bound_value_function}`,
  `\label{TH:market_making_well_posedness_single}` (`main.tex`, `arXiv:2511.02518v2`, lines
  398–415, 754–764, 1839–1919).

## Formalization notes

See `README.md#formalization-notes` Item 3.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section PumpBuyCarrier

/-- Gapped admissible bid order-book density `200 * 1_{[-1/100, -1/200]}` (`U_B = 1 / 100`,
total depth `Φ_B(U_B) = 1`, vanishing near `0`). -/
def gapDensityBid : ℝ → ℝ := (Icc (-(1 / 100)) (-(1 / 200))).indicator (fun _ ↦ 200)

/-- Function-level unfolding of `gapDensityBid`. -/
theorem gapDensityBid_def :
    gapDensityBid = (Icc (-(1 / 100) : ℝ) (-(1 / 200))).indicator (fun _ ↦ 200) := by rfl

/-- Pointwise evaluation of `gapDensityBid`. -/
@[simp, grind =]
theorem gapDensityBid_apply (u : ℝ) :
    gapDensityBid u = (Icc (-(1 / 100) : ℝ) (-(1 / 200))).indicator (fun _ ↦ 200) u := by rfl

/-- Gapped admissible ask order-book density `1_{[1/2, 1]}` (`U_A = 1`, total depth
`Φ_A(+∞) = 1 / 2`, vanishing on `[0, 1 / 2)` so `Φ_A⁻¹(y) ≥ 1 / 2` for `y > 0`). -/
def gapDensityAsk : ℝ → ℝ := (Icc (1 / 2) 1).indicator (fun _ ↦ 1)

/-- Function-level unfolding of `gapDensityAsk`. -/
theorem gapDensityAsk_def :
    gapDensityAsk = (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) := by rfl

/-- Pointwise evaluation of `gapDensityAsk`. -/
@[simp, grind =]
theorem gapDensityAsk_apply (u : ℝ) :
    gapDensityAsk u = (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) u := by rfl

/-- Admissibility of `(gapDensityBid, gapDensityAsk)` with truncation bounds `UB = 1 / 100`
and `UA = 1`. -/
theorem isAdmissibleOrderBook_gapDensity :
    IsAdmissibleOrderBook gapDensityBid gapDensityAsk (1 / 100) 1 := by
  rw [isAdmissibleOrderBook_iff, isIntegrableOrderBook_iff, isRightTruncatedOrderBook_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by norm_num, zero_lt_one, ?_, ?_⟩
  · exact fun u _ ↦ indicator_nonneg (fun _ _ ↦ by norm_num) u
  · exact fun u _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) u
  · have heq : (fun u ↦ (1 + |u|) * gapDensityBid u) =
        (Icc (-(1 / 100)) (-(1 / 200))).indicator (fun u ↦ (1 + |u|) * 200) := by
      ext u
      rw [gapDensityBid_apply]
      by_cases hu : u ∈ Icc (-(1 / 100) : ℝ) (-(1 / 200))
      · rw [indicator_of_mem hu, indicator_of_mem hu]
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
    rw [heq]
    exact ((((continuous_const.add continuous_abs).mul_const
      200).continuousOn.integrableOn_Icc)
      |>.integrable_indicator measurableSet_Icc).integrableOn
  · have heq : (fun u ↦ (1 + u) * gapDensityAsk u) =
        (Icc (1 / 2) 1).indicator (fun u ↦ 1 + u) := by
      ext u
      rw [gapDensityAsk_apply]
      by_cases hu : u ∈ Icc (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hu, indicator_of_mem hu, mul_one]
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
    rw [heq]
    exact (((continuous_const.add continuous_id).continuousOn.integrableOn_Icc)
      |>.integrable_indicator measurableSet_Icc).integrableOn
  · exact ae_of_all _ fun u hu ↦
      indicator_of_notMem (fun hmem ↦ hu.not_ge (mem_Icc.mp hmem).1) _
  · exact ae_of_all _ fun u hu ↦
      indicator_of_notMem (fun hmem ↦ hu.not_ge (mem_Icc.mp hmem).2) _

/-- Total ask-side liquidity `totalLiquidityAsk gapDensityAsk = 1 / 2`. -/
theorem totalLiquidityAsk_gapDensityAsk : totalLiquidityAsk gapDensityAsk = 1 / 2 := by
  rw [totalLiquidityAsk_apply]
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Ici 0 := fun u hu ↦ by
    rw [mem_Ici]; exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hu.1
  rw [gapDensityAsk_def, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma cumLiquidityAsk_gapDensityAsk_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) :
    cumLiquidityAsk gapDensityAsk x = 0 := by
  rw [cumLiquidityAsk_apply, gapDensityAsk_def, setIntegral_indicator measurableSet_Icc]
  have hinter : Ioc 0 x ∩ Icc (1 / 2) 1 ⊆ {1 / 2} := by
    rintro u ⟨hu1, hu2⟩
    exact mem_singleton_iff.mpr (le_antisymm (hu1.2.trans hx) hu2.1)
  have hvol0 : volume (Ioc 0 x ∩ Icc (1 / 2) 1) = 0 :=
    measure_mono_null hinter (by simp)
  rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]

/-- Lower bound `1 / 2 ≤ invLiquidityAsk gapDensityAsk y` for all `y ∈ (0, 1 / 2]`. -/
theorem half_le_invLiquidityAsk_gapDensityAsk {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    1 / 2 ≤ invLiquidityAsk gapDensityAsk y := by
  have hbook := isAdmissibleOrderBook_gapDensity
  have htot : y ∈ Icc 0 (totalLiquidityAsk gapDensityAsk) := by
    rw [totalLiquidityAsk_gapDensityAsk]; exact ⟨hy0.le, hy1⟩
  by_contra! hlt
  have hcum := cumLiquidityAsk_invLiquidityAsk hbook htot
  rw [cumLiquidityAsk_gapDensityAsk_of_le_half hlt.le] at hcum
  linarith

/-- Deterministic `M`-buy impulse strategy (`M ≥ 1`) with zero option quotes (`α = β = 0`), no
sell impulses, and `M` strictly increasing buy impulses at `(j + 1) / (2 * M) ∈ (0, 1 / 2]` of
size `1 / (4 * M²)`. -/
def pumpBuyStrategy (Ω : Type*) (M : ℕ) : OptionUnderlyingStrategy Ω where
  alpha := fun _ _ ↦ 0
  beta := fun _ _ ↦ 0
  sellTimes := fun _ _ ↦ ⊤
  sellSizes := fun _ _ ↦ 0
  buyTimes := fun j _ ↦ if j < M then (((j : ℝ) + 1) / (2 * (M : ℝ)) : ℝ) else ⊤
  buySizes := fun j _ ↦ if j < M then 1 / (4 * (M : ℝ) ^ 2) else 0

/-- Buy step timestamp `(j + 1) / (2 * (M + 1))`. -/
def pumpStepTime (M j : ℕ) : ℝ :=
  ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ))

/-- Function-level unfolding of `pumpStepTime`. -/
theorem pumpStepTime_def (M : ℕ) :
    pumpStepTime M = fun j : ℕ ↦ ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ)) := by rfl

/-- Pointwise evaluation of `pumpStepTime`. -/
@[simp, grind =]
theorem pumpStepTime_apply (M j : ℕ) :
    pumpStepTime M j = ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ)) := by rfl

/-- Evaluation of `alpha` on `pumpBuyStrategy`. -/
@[simp, grind =]
theorem pumpBuyStrategy_alpha (Ω : Type*) (M : ℕ) (t : ℝ) (ω : Ω) :
    (pumpBuyStrategy Ω M).alpha t ω = 0 := by rfl

/-- Evaluation of `beta` on `pumpBuyStrategy`. -/
@[simp, grind =]
theorem pumpBuyStrategy_beta (Ω : Type*) (M : ℕ) (t : ℝ) (ω : Ω) :
    (pumpBuyStrategy Ω M).beta t ω = 0 := by rfl

/-- Evaluation of `sellSizes` on `pumpBuyStrategy`. -/
@[simp, grind =]
theorem pumpBuyStrategy_sellSizes (Ω : Type*) (M i : ℕ) (ω : Ω) :
    (pumpBuyStrategy Ω M).sellSizes i ω = 0 := by rfl

@[simp, grind =]
lemma pumpBuyStrategy_sellTimes_eq_top (Ω : Type*) (M i : ℕ) (ω : Ω) :
    (pumpBuyStrategy Ω M).sellTimes i ω = ⊤ := by simp [pumpBuyStrategy]

lemma pumpBuyStrategy_buyTimes_of_lt {Ω : Type*} {M j : ℕ} (hj : j < M) (ω : Ω) :
    (pumpBuyStrategy Ω M).buyTimes j ω = (((j : ℝ) + 1) / (2 * (M : ℝ)) : ℝ) := by
  simp only [pumpBuyStrategy]; rw [ite_eq_left_iff]; intro h; exact absurd hj h

lemma pumpBuyStrategy_buyTimes_of_ge {Ω : Type*} {M j : ℕ} (hj : M ≤ j) (ω : Ω) :
    (pumpBuyStrategy Ω M).buyTimes j ω = ⊤ := by
  simp only [pumpBuyStrategy]; rw [ite_eq_right_iff]; intro h; exact absurd hj h.not_ge

lemma pumpBuyStrategy_buySizes_of_lt {Ω : Type*} {M j : ℕ} (hj : j < M) (ω : Ω) :
    (pumpBuyStrategy Ω M).buySizes j ω = 1 / (4 * (M : ℝ) ^ 2) := by
  simp only [pumpBuyStrategy]; rw [ite_eq_left_iff]; intro h; exact absurd hj h

lemma pumpBuyStrategy_stoppingCountingProcess_sell (Ω : Type*) (M : ℕ) (u : ℝ) (ω : Ω) :
    stoppingCountingProcess (pumpBuyStrategy Ω M).sellTimes u ω = 0 := by
  simp [pumpBuyStrategy]

lemma pumpBuyStrategy_stoppingCountingProcess_buy (Ω : Type*) (M : ℕ) (u : ℝ) (ω : Ω) :
    stoppingCountingProcess (pumpBuyStrategy Ω M).buyTimes u ω =
      ∑ j ∈ Finset.range M, if ((j : ℝ) + 1) / (2 * (M : ℝ)) ≤ u then (1 : ℝ) else 0 := by
  have hgt : ∀ j ≥ M, (u : WithTop ℝ) < (pumpBuyStrategy Ω M).buyTimes j ω := fun j hj ↦ by
    rw [pumpBuyStrategy_buyTimes_of_ge hj]; exact WithTop.coe_lt_top u
  rw [stoppingCountingProcess_eq_sum_range_of_gt hgt]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [pumpBuyStrategy_buyTimes_of_lt (Finset.mem_range.mp hj)]
  simp only [WithTop.coe_le_coe]

lemma pumpBuyStrategy_stoppingCountingProcess_buy_one (Ω : Type*) {M : ℕ} (hM : 1 ≤ M)
    (ω : Ω) :
    stoppingCountingProcess (pumpBuyStrategy Ω M).buyTimes 1 ω = (M : ℝ) := by
  rw [pumpBuyStrategy_stoppingCountingProcess_buy]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hcongr : (∑ j ∈ Finset.range M,
      if ((j : ℝ) + 1) / (2 * (M : ℝ)) ≤ 1 then (1 : ℝ) else 0) =
      ∑ _ ∈ Finset.range M, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : (j : ℝ) + 1 ≤ M := by exact_mod_cast (Finset.mem_range.mp hj)
    have hle : ((j : ℝ) + 1) / (2 * (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    simp [hle]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Pathwise underlying inventory bounds `0 ≤ Q_u ≤ 1` for `pumpBuyStrategy Ω (M + 1)`. -/
theorem pumpBuyStrategy_underlyingInventoryProcess_bounds {Ω : Type*} (M : ℕ) {u : ℝ} (ω : Ω) :
    0 ≤ underlyingInventoryProcess 0 (pumpBuyStrategy Ω (M + 1)) 0 u ω ∧
      underlyingInventoryProcess 0 (pumpBuyStrategy Ω (M + 1)) 0 u ω ≤ 1 := by
  rw [underlyingInventoryProcess_apply, stoppingSumFrom_eq_sum_range_of_gt (M := 0)
    (fun i _ ↦ by rw [pumpBuyStrategy_sellTimes_eq_top]; exact WithTop.coe_lt_top _),
    Finset.range_zero, Finset.sum_empty, sub_zero, zero_add,
    stoppingSumFrom_eq_sum_range_of_gt (M := M + 1)
      (fun j hj ↦ by rw [pumpBuyStrategy_buyTimes_of_ge hj]; exact WithTop.coe_lt_top _)]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (M + 1),
      if (0 : WithTop ℝ) ≤ (pumpBuyStrategy Ω (M + 1)).buyTimes j ω ∧
        (pumpBuyStrategy Ω (M + 1)).buyTimes j ω ≤ (u : WithTop ℝ) then
        (pumpBuyStrategy Ω (M + 1)).buySizes j ω else 0 := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    split_ifs
    · rw [pumpBuyStrategy_buySizes_of_lt (Finset.mem_range.mp hj)]; positivity
    · exact le_rfl
  have hle : (∑ j ∈ Finset.range (M + 1),
      if (0 : WithTop ℝ) ≤ (pumpBuyStrategy Ω (M + 1)).buyTimes j ω ∧
        (pumpBuyStrategy Ω (M + 1)).buyTimes j ω ≤ (u : WithTop ℝ) then
        (pumpBuyStrategy Ω (M + 1)).buySizes j ω else 0) ≤ 1 := by
    let ξ0 : ℝ := 1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)
    calc ∑ j ∈ Finset.range (M + 1),
          (if (0 : WithTop ℝ) ≤ (pumpBuyStrategy Ω (M + 1)).buyTimes j ω ∧
            (pumpBuyStrategy Ω (M + 1)).buyTimes j ω ≤ (u : WithTop ℝ) then
              (pumpBuyStrategy Ω (M + 1)).buySizes j ω else 0)
        ≤ ∑ _ ∈ Finset.range (M + 1), ξ0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          split_ifs
          · rw [pumpBuyStrategy_buySizes_of_lt (Finset.mem_range.mp hj)]
          · dsimp only [ξ0]; positivity
      _ = ((M + 1 : ℕ) : ℝ) * (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 1 := by
          have hM1 : (1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
          rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  exact ⟨hnn, hle⟩

/-- `pumpBuyStrategy Ω M` satisfies strict Definition 2.2 (`IsAdmissibleStrategy`) whenever
`1 ≤ M`. -/
theorem isAdmissibleStrategy_pumpBuyStrategy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ} (hM : 1 ≤ M) :
    IsAdmissibleStrategy ℱ μ gapDensityBid gapDensityAsk 1 2 1 0 (pumpBuyStrategy Ω M) := by
  have hbook := isAdmissibleOrderBook_gapDensity
  have htotA : totalLiquidityAsk gapDensityAsk = 1 / 2 := totalLiquidityAsk_gapDensityAsk
  rw [isAdmissibleStrategy_iff]
  have hpred0 : (filtrationNNReal ℱ).IsPredictable (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    @measurable_const ℝ (ℝ≥0 × Ω) _ (filtrationNNReal ℱ).predictable 0
  have hst_const (c : WithTop ℝ) : IsStoppingTime ℱ (fun _ : Ω ↦ c) := by
    intro t
    by_cases h : c ≤ (t : WithTop ℝ)
    · convert @MeasurableSet.univ Ω (ℱ t) using 1; ext ω; simp [h]
    · convert @MeasurableSet.empty Ω (ℱ t) using 1; ext ω; simp [h]
  have hS0 : (fun ω : Ω ↦ stoppingCountingProcess (pumpBuyStrategy Ω M).sellTimes 1 ω) = 0 :=
    funext fun ω ↦ pumpBuyStrategy_stoppingCountingProcess_sell Ω M 1 ω
  have hBM : (fun ω : Ω ↦ stoppingCountingProcess (pumpBuyStrategy Ω M).buyTimes 1 ω) =
      fun _ ↦ (M : ℝ) :=
    funext fun ω ↦ pumpBuyStrategy_stoppingCountingProcess_buy_one Ω hM ω
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨hpred0, hpred0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; rw [isAdmissibleQuotePair_iff]; exact ⟨le_rfl, le_rfl⟩
  · intro i; exact ⟨hst_const ⊤, @measurable_const ℝ Ω _ _ 0⟩
  · intro j; exact ⟨hst_const _, @measurable_const ℝ Ω _ _ _⟩
  · intro i ω; simp [pumpBuyStrategy]
  · intro u ω; exact ⟨0, fun i _ ↦ WithTop.coe_lt_top u⟩
  · intro j ω
    dsimp only [pumpBuyStrategy]
    split_ifs with hj1 hj2 hj2
    · refine ⟨WithTop.coe_lt_coe.mpr (by positivity), WithTop.coe_le_coe.mpr ?_, fun _ ↦ ?_⟩
      · have h1 : (j : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · rw [WithTop.coe_lt_coe]
        have h1 : (j : ℝ) + 1 < ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        exact div_lt_div_of_pos_right h1 (by positivity)
    · exact ⟨WithTop.coe_lt_coe.mpr (by positivity), le_top, fun _ ↦ WithTop.coe_lt_top _⟩
    · omega
    · exact ⟨WithTop.coe_lt_top 0, le_rfl, fun h ↦ absurd h (lt_irrefl ⊤)⟩
  · intro u ω
    exact ⟨M, fun j hj ↦ by rw [pumpBuyStrategy_buyTimes_of_ge hj]; exact WithTop.coe_lt_top u⟩
  · intro i ω
    simp only [pumpBuyStrategy, sub_zero]
    exact ⟨le_rfl, cumLiquidityBid_nonneg hbook.integrable _, by rw [htotA]; norm_num⟩
  · intro j ω
    dsimp only [pumpBuyStrategy]
    rw [htotA]
    split_ifs
    · refine ⟨by positivity, ?_⟩
      have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · exact ⟨le_rfl, by norm_num⟩
  · rw [hS0]; exact integrable_zero Ω ℝ μ
  · rw [hS0]; exact MemLp.zero
  · rw [hBM]; exact integrable_const (M : ℝ)
  · rw [hBM]; exact memLp_const (M : ℝ)

lemma pumpBuySize_mem_Icc (M : ℕ) :
    (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) ∈ Icc 0 (totalLiquidityAsk gapDensityAsk) := by
  rw [totalLiquidityAsk_gapDensityAsk]
  refine ⟨by positivity, ?_⟩
  have hM2 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

section PumpCoupledSystem

/-- Genuinely coupled market system built from `(coupledStateP, coupledStateD, coupledStateS)`
driven by unit-rate exogenous Poisson arrivals `(N, τ)` (with marks `markMinus = markPlus = 1 / 2`)
and strategy `γ = pumpBuyStrategy Ω (M + 1)`, satisfying non-oracle `IsControlledMarketSystem`,
`IsDynamicallyAdmissibleBidSizes`, `IsOptionFlowIntegrable`, and pathwise lower bound
`2 + ((M + 1) : ℝ) / 4 - (1 / 200) * N u ω ≤ P_u(ω)` for `u ∈ [1 / 2, 1]`. -/
theorem pumpControlledSystem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {N : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hτ_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hτ0 : ∀ ω, 0 < τ 0 ω)
    (hN_count : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω)
    (hN_int : IsStochasticIntensity ℱ μ N (fun _ _ ↦ 1))
    (hτ_meas : ∀ n : ℕ, Measurable (τ n)) :
    let fB := gapDensityBid
    let fA := gapDensityAsk
    let φ := ProbabilityTheory.callPayoff 2
    let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
    let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
    let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
    let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
    let e : MarketState := ⟨2, 0, 1, 1, 1⟩
    ∃ (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
      (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ),
      (∀ M : ℕ,
        let γ := pumpBuyStrategy Ω (M + 1)
        IsAdmissibleStrategy ℱ μ fB fA 1 e.p e.s 0 γ ∧
        IsDynamicallyAdmissibleBidSizes fB (P γ) (S γ) γ 0 1 ∧
        IsOptionFlowIntegrable μ lamB lamA
          (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ 0 1 ∧
        IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          1 0 1 1 0 1 (1 / 100) 1 1 1 (1 / 2) 1 0 0 1 0 1 e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ) ∧
      (∀ M : ℕ, ∀ u ∈ Icc (1 / 2 : ℝ) 1, ∀ ω : Ω,
        2 + ((M + 1 : ℕ) : ℝ) / 4 - (1 / 200) * N u ω ≤ P (pumpBuyStrategy Ω (M + 1)) u ω) ∧
      (∀ M : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ ω : Ω,
        P (pumpBuyStrategy Ω (M + 1)) u ω ≤
          2 + (1 / 2) * (2 * N u ω + ((M + 1 : ℕ) : ℝ)) ∧
        0 ≤ S (pumpBuyStrategy Ω (M + 1)) u ω ∧
        S (pumpBuyStrategy Ω (M + 1)) u ω ≤ 1 + (2 * N u ω + ((M + 1 : ℕ) : ℝ))) ∧
      (∀ γ, Nb γ = N ∧ Na γ = N) := by
  classical
  dsimp only
  let fB := gapDensityBid
  let fA := gapDensityAsk
  let φ := ProbabilityTheory.callPayoff 2
  let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
  let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
  let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
  let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
  let e : MarketState := ⟨2, 0, 1, 1, 1⟩
  let h_ex : ∀ ω, ∃ M, ∀ k ≥ M, (1 : ℝ) < τ k ω := fun ω ↦ (hτ_ord ω).exists_forall_gt 1
  let P_sys (γ : OptionUnderlyingStrategy Ω) (u : ℝ) (ω : Ω) : ℝ :=
    if hst : (∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ.sellTimes k ω') ∧
        (∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ.buyTimes j ω') then
      coupledStateP fB fA 1 1 (1 / 2) 1 1 e τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
        γ h_ex h_ex hst.1 hst.2 u ω
    else 2
  let D_sys (γ : OptionUnderlyingStrategy Ω) (u : ℝ) (ω : Ω) : ℝ :=
    if hst : (∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ.sellTimes k ω') ∧
        (∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ.buyTimes j ω') then
      coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
        γ h_ex h_ex hst.1 hst.2 u ω
    else 0
  let S_sys (γ : OptionUnderlyingStrategy Ω) (u : ℝ) (ω : Ω) : ℝ :=
    if hst : (∀ ω', ∃ M, ∀ k ≥ M, (1 : WithTop ℝ) < γ.sellTimes k ω') ∧
        (∀ ω', ∃ M, ∀ j ≥ M, (1 : WithTop ℝ) < γ.buyTimes j ω') then
      coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
        γ h_ex h_ex hst.1 hst.2 u ω
    else 1
  let lamM_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℝ) (_ : Ω) : ℝ := 1
  let lamP_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℝ) (_ : Ω) : ℝ := 1
  let NM_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let NP_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let Nb_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let Na_sys (_ : OptionUnderlyingStrategy Ω) : ℝ → Ω → ℝ := N
  let τM_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  let τP_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  let markM_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℕ) (_ : Ω) : ℝ := 1 / 2
  let markP_sys (_ : OptionUnderlyingStrategy Ω) (_ : ℕ) (_ : Ω) : ℝ := 1 / 2
  let τb_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  let τa_sys (_ : OptionUnderlyingStrategy Ω) : ℕ → Ω → ℝ := τ
  refine ⟨P_sys, D_sys, S_sys, lamM_sys, lamP_sys, NM_sys, NP_sys, Nb_sys, Na_sys,
    τM_sys, τP_sys, markM_sys, markP_sys, τb_sys, τa_sys, ?_, ?_, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
  · intro M
    let γ := pumpBuyStrategy Ω (M + 1)
    have hadm := isAdmissibleStrategy_pumpBuyStrategy ℱ μ (Nat.succ_pos M)
    have h_stM : ∀ ω', ∃ K, ∀ k ≥ K, (1 : WithTop ℝ) < γ.sellTimes k ω' :=
      fun _ ↦ ⟨0, fun _ _ ↦ WithTop.coe_lt_top _⟩
    have h_stP : ∀ ω', ∃ K, ∀ j ≥ K, (1 : WithTop ℝ) < γ.buyTimes j ω' :=
      fun ω' ↦ ⟨M + 1, fun j hj ↦ by
        rw [pumpBuyStrategy_buyTimes_of_ge hj ω']; exact WithTop.coe_lt_top _⟩
    have hP_eq : P_sys γ = coupledStateP fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP := by
      ext u ω; dsimp only [P_sys]; split_ifs with h
      · rfl
      · exact absurd ⟨h_stM, h_stP⟩ h
    have hD_eq : D_sys γ = coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP := by
      ext u ω; dsimp only [D_sys]; split_ifs with h
      · rfl
      · exact absurd ⟨h_stM, h_stP⟩ h
    have hS_eq : S_sys γ = coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP := by
      ext u ω; dsimp only [S_sys]; split_ifs with h
      · rfl
      · exact absurd ⟨h_stM, h_stP⟩ h
    have hdyn : IsDynamicallyAdmissibleBidSizes fB (P_sys γ) (S_sys γ) γ 0 1 := by
      rw [hP_eq, hS_eq]
      exact coupledState_isDynamicallyAdmissibleBidSizes_of_noSell h_ex h_ex h_stM h_stP
        fun k ω ↦ by rw [pumpBuyStrategy_sellTimes_eq_top]; exact WithTop.coe_lt_top 1
    have hopt : IsOptionFlowIntegrable μ lamB lamA
        (marketStateProcess (P_sys γ) (D_sys γ) (S_sys γ) (lamM_sys γ) (lamP_sys γ)) γ 0 1 := by
      have hz : ∀ u ω, (γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω)
          (marketStateProcess (P_sys γ) (D_sys γ) (S_sys γ) (lamM_sys γ) (lamP_sys γ) u ω)) =
          0 := fun _ _ ↦ by simp [γ, pumpBuyStrategy]
      have hzA : ∀ u ω, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω)
          (marketStateProcess (P_sys γ) (D_sys γ) (S_sys γ) (lamM_sys γ) (lamP_sys γ) u ω)) =
          0 := fun _ _ ↦ by simp [γ, pumpBuyStrategy]
      rw [isOptionFlowIntegrable_iff]
      simp_rw [hz, hzA]
      simp only [integral_zero]
      exact ⟨ae_of_all _ fun _ ↦ integrableOn_zero, ae_of_all _ fun _ ↦ integrableOn_zero,
        integrable_zero _ _ _, integrable_zero _ _ _⟩
    have hst_const (c : WithTop ℝ) : IsStoppingTime ℱ (fun _ : Ω ↦ c) := by
      intro t
      by_cases hle : c ≤ (t : WithTop ℝ)
      · convert @MeasurableSet.univ Ω (ℱ t) using 1; ext ω; simp [hle]
      · convert @MeasurableSet.empty Ω (ℱ t) using 1; ext ω; simp [hle]
    have htraj : IsControlledStateTrajectory ℱ μ fB fA 1 0 1 1 0 1 (1 / 100) 1 1 1 (1 / 2)
        1 1 e (P_sys γ) (D_sys γ) (S_sys γ) (lamM_sys γ) (lamP_sys γ)
        (NM_sys γ) (NP_sys γ) (τM_sys γ) (τP_sys γ) (markM_sys γ) (markP_sys γ) γ :=
      { init_valid := by rw [MarketState.isDomainValid_iff]; norm_num
        spread_init := by norm_num
        hbook := isAdmissibleOrderBook_gapDensity
        hη := by norm_num
        int_minus := hN_int
        int_plus := hN_int
        orderly_minus := hτ_ord
        pos_minus := hτ0
        count_minus := hN_count
        meas_minus := fun k ↦ ⟨hτ_meas k, measurable_const⟩
        orderly_plus := hτ_ord
        pos_plus := hτ0
        count_plus := hN_count
        meas_plus := fun l ↦ ⟨hτ_meas l, measurable_const⟩
        hsell_st := fun _ ↦ ⟨hst_const ⊤, @measurable_const ℝ Ω _ _ 0⟩
        hbuy_st := fun _ ↦ ⟨hst_const _, @measurable_const ℝ Ω _ _ _⟩
        strat_pos := ⟨fun _ _ ↦ WithTop.coe_lt_top 0, fun j ω ↦ by
          dsimp only [γ, pumpBuyStrategy]
          split_ifs
          · exact WithTop.coe_lt_coe.mpr (by positivity)
          · exact WithTop.coe_lt_top 0⟩
        h_stM := h_stM
        h_stP := h_stP
        lam_rightContinuous := fun _ _ _ ↦ ⟨continuousWithinAt_const, continuousWithinAt_const⟩
        sde_minus := fun ω s hs ↦ by
          dsimp only [lamM_sys, e]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1]; ring
        sde_plus := fun ω s hs ↦ by
          dsimp only [lamP_sys, e]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1]; ring
        P_eq := hP_eq
        D_eq := hD_eq
        S_eq := hS_eq }
    have hinv_anchor : IsPostJumpAnchorInvariant 1 1 (1 / 2) 1 (P_sys γ) (D_sys γ) (S_sys γ) := by
      rw [hP_eq, hD_eq, hS_eq]
      exact coupledState_isPostJumpAnchorInvariant_of_eta_one isAdmissibleOrderBook_gapDensity
        zero_le_one zero_le_one (by rw [bestBid_apply]; norm_num) le_rfl (by norm_num)
        τ τ (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP
    have hlamB_m : Measurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        lamB z.1 z.2.1 z.2.2.1
          ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
      measurable_const
    have hlamA_m : Measurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        lamA z.1 z.2.1 z.2.2.1
          ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
      Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
        measurable_const measurable_const
    have hg_m : Measurable (fun z : ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        g z.1 z.2.1 z.2.2.1
          ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
      measurable_const.mul ((measurable_fst.comp measurable_snd).pow_const 2)
    have hh_m : Measurable (fun z : ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        h z.1 z.2.1 z.2.2.1
          ⟨z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩) :=
      measurable_const.mul
        (((measurable_of_countable (f := fun n : ℤ ↦ (n : ℝ))).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).pow_const 2)
    have hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
        1 0 1 1 0 1 (1 / 100) 1 1 1 (1 / 2) 1 0 0 1 0 1 e
        P_sys D_sys S_sys lamM_sys lamP_sys NM_sys NP_sys Nb_sys Na_sys
        τM_sys τP_sys markM_sys markP_sys τb_sys τa_sys γ :=
      { state_traj := htraj
        anchor_inv := hinv_anchor
        int_opt_bid := hN_int
        int_opt_ask := by
          have heq : (fun u (ω : Ω) ↦ lamA u (γ.alpha u ω) (γ.beta u ω)
              (marketStateProcess (P_sys γ) (D_sys γ) (S_sys γ) (lamM_sys γ)
                (lamP_sys γ) u ω)) = fun _ _ ↦ 1 := by
            ext u ω; simp [γ, pumpBuyStrategy, lamA]
          rw [heq]; exact hN_int
        orderly_opt_bid := hτ_ord
        pos_opt_bid := hτ0
        count_opt_bid := hN_count
        orderly_opt_ask := hτ_ord
        pos_opt_ask := hτ0
        count_opt_ask := hN_count
        phi_measurable := by
          rw [show φ = ProbabilityTheory.callPayoff 2 from rfl, ProbabilityTheory.callPayoff_def]
          exact (continuous_id.sub continuous_const).measurable.max measurable_const
        lamB_measurable := hlamB_m
        lamA_measurable := hlamA_m
        g_measurable := hg_m
        h_measurable := hh_m }
    exact ⟨hadm, hdyn, hopt, hsys⟩
  · intro M u hu ω
    let γ := pumpBuyStrategy Ω (M + 1)
    have h_stM : ∀ ω', ∃ K, ∀ k ≥ K, (1 : WithTop ℝ) < γ.sellTimes k ω' :=
      fun _ ↦ ⟨0, fun _ _ ↦ WithTop.coe_lt_top _⟩
    have h_stP : ∀ ω', ∃ K, ∀ j ≥ K, (1 : WithTop ℝ) < γ.buyTimes j ω' :=
      fun ω' ↦ ⟨M + 1, fun j hj ↦ by
        rw [pumpBuyStrategy_buyTimes_of_ge hj ω']; exact WithTop.coe_lt_top _⟩
    have hu0T : u ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hu.1, hu.2⟩
    have hspec := coupledState_spec (r := 1) (ρ := 1) (δ := 1 / 2) (T := 1) (e := e)
      (markMinus := fun _ _ ↦ 1 / 2) (markPlus := fun _ _ ↦ 1 / 2)
      isAdmissibleOrderBook_gapDensity (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num)
      hτ_ord hτ_ord h_stM h_stP
    have hP_spec := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu0T
    have hD_sol := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.1 u hu0T
    have hJP_sum := hspec.2.2 ω |>.2.2.2.2.2.2.2.1 u hu0T
    have hJP0 : coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω +
        coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
          (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω ≤ 0 := by
      simpa using hJP_sum
    have hJP_nn : 0 ≤ coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω := by
      have h0 := (hspec.2.2 ω).1
      have hm := (hspec.2.2 ω).2.2.2.1
      rw [← h0]
      exact hm ⟨le_rfl, zero_le_one⟩ hu0T hu0T.1
    have hJM_nn : 0 ≤ coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω := by
      have h0 := (hspec.2.2 ω).2.1
      have hm := (hspec.2.2 ω).2.2.2.2.1
      rw [← h0]
      exact hm ⟨le_rfl, zero_le_one⟩ hu0T hu0T.1
    have hD0_eq : coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω = 0 := by
      have hDi : IntegrableOn (fun v ↦ coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ
          (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP v ω) (Ioc 0 u) :=
        ((hspec.2.2 ω).2.2.2.2.2.2.1 u hu0T).1
      have hvoc := variationOfConstants_linear_integral_eq (a := 1) (x0 := 0) (F := fun _ ↦ 0)
        hu0T.1 hDi integrableOn_zero
        (fun s hs ↦ by
          have hs0T : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu0T.2⟩
          have hDs := (hspec.2.2 ω).2.2.2.2.2.2.2.2.2.2.1 s hs0T
          have hJ0 := (hspec.2.2 ω).2.2.2.2.2.2.2.1 s hs0T
          have hJPn : 0 ≤ coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
              (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω := by
            rw [← (hspec.2.2 ω).1]
            exact (hspec.2.2 ω).2.2.2.1 ⟨le_rfl, zero_le_one⟩ hs0T hs0T.1
          have hJMn : 0 ≤ coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
              (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω := by
            rw [← (hspec.2.2 ω).2.1]
            exact (hspec.2.2 ω).2.2.2.2.1 ⟨le_rfl, zero_le_one⟩ hs0T hs0T.1
          have hJdiff : coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
              (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω -
              coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
                (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω = 0 := by
            have hJ0' : coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
                (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω +
                coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
                  (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω ≤ 0 := by
              simpa using hJ0
            linarith
          dsimp only [e] at hDs ⊢; linarith)
      rw [hvoc, monotoneExpResidual_apply]; simp
    have hact : ∀ j < M + 1,
        (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (u : WithTop ℝ) := by
      intro j hj
      rw [pumpBuyStrategy_buyTimes_of_lt hj ω, WithTop.coe_pos, WithTop.coe_le_coe]
      refine ⟨by positivity, ?_⟩
      have hj1 : (j : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      have hdiv : ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hdiv.trans hu.1
    have hinj : ∀ j₁ < M + 1, ∀ j₂ < M + 1, γ.buyTimes j₁ ω = γ.buyTimes j₂ ω → j₁ = j₂ := by
      intro j₁ h1 j₂ h2 heq
      rw [pumpBuyStrategy_buyTimes_of_lt h1 ω, pumpBuyStrategy_buyTimes_of_lt h2 ω,
        WithTop.coe_eq_coe] at heq
      have hden : (2 * ((M + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hnum := (div_left_inj₀ hden).mp heq
      have hnat : (j₁ : ℝ) = j₂ := by linarith
      exact_mod_cast hnat
    have hinv_ge : ∀ j, γ.buyTimes j ω ≤ ((1 : ℝ) : WithTop ℝ) →
        (1 / 2 : ℝ) ≤ invLiquidityAsk fA (max 0 (min (γ.buySizes j ω) (totalLiquidityAsk fA))) := by
      intro j hj
      by_cases hjm : j < M + 1
      · rw [pumpBuyStrategy_buySizes_of_lt hjm ω]
        have hmem := pumpBuySize_mem_Icc M
        have hmax : max 0 (min (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) (totalLiquidityAsk fA)) =
            1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2) := by
          rw [min_eq_left hmem.2, max_eq_right hmem.1]
        rw [hmax]
        have hy1 : (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / 2 := by
          rw [← totalLiquidityAsk_gapDensityAsk]; exact hmem.2
        exact half_le_invLiquidityAsk_gapDensityAsk (by positivity) hy1
      · have hjge : M + 1 ≤ j := not_lt.mp hjm
        rw [pumpBuyStrategy_buyTimes_of_ge hjge ω] at hj
        exact absurd hj (not_le_of_gt (WithTop.coe_lt_top 1))
    have hjp := coupledStateJP_ge_sub (r := 1) (ρ := 1) (δ := 1 / 2) (η := 1) (T := 1) (e := e)
      (markMinus := fun _ _ ↦ 1 / 2) (markPlus := fun _ _ ↦ 1 / 2)
      isAdmissibleOrderBook_gapDensity zero_le_one (by norm_num) hu0T.1 hu0T.2
      h_ex h_ex h_stM h_stP (fun k ω' ↦ by
        rw [pumpBuyStrategy_sellTimes_eq_top]; exact WithTop.coe_lt_top 1)
      (M + 1) ω hact hinj hinv_ge
    have hP_eq_dif : P_sys γ u ω = coupledStateP fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω := by
      dsimp only [P_sys]; split_ifs with h
      · exact rfl
      · exact absurd ⟨h_stM, h_stP⟩ h
    rw [hP_eq_dif, hP_spec, hD0_eq, add_zero, hN_count u hu0T.1 ω]
    dsimp only [e]
    linarith only [hjp]
  · intro M u hu ω
    let γ := pumpBuyStrategy Ω (M + 1)
    have h_stM : ∀ ω', ∃ K, ∀ k ≥ K, (1 : WithTop ℝ) < γ.sellTimes k ω' :=
      fun _ ↦ ⟨0, fun _ _ ↦ WithTop.coe_lt_top _⟩
    have h_stP : ∀ ω', ∃ K, ∀ j ≥ K, (1 : WithTop ℝ) < γ.buyTimes j ω' :=
      fun ω' ↦ ⟨M + 1, fun j hj ↦ by
        rw [pumpBuyStrategy_buyTimes_of_ge hj ω']; exact WithTop.coe_lt_top _⟩
    have hspec := coupledState_spec (r := 1) (ρ := 1) (δ := 1 / 2) (T := 1) (e := e)
      (markMinus := fun _ _ ↦ 1 / 2) (markPlus := fun _ _ ↦ 1 / 2)
      isAdmissibleOrderBook_gapDensity (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num)
      hτ_ord hτ_ord h_stM h_stP
    have hP_eq_dif : P_sys γ u ω = coupledStateP fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω := by
      dsimp only [P_sys]; split_ifs with h
      · exact rfl
      · exact absurd ⟨h_stM, h_stP⟩ h
    have hS_eq_dif : S_sys γ u ω = coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω := by
      dsimp only [S_sys]; split_ifs with h
      · exact rfl
      · exact absurd ⟨h_stM, h_stP⟩ h
    have h_st : stoppingCountingProcess γ.sellTimes u ω = 0 :=
      pumpBuyStrategy_stoppingCountingProcess_sell Ω (M + 1) u ω
    have h_bt : stoppingCountingProcess γ.buyTimes u ω ≤ ((M + 1 : ℕ) : ℝ) := by
      rw [show γ.buyTimes = (pumpBuyStrategy Ω (M + 1)).buyTimes from rfl,
        pumpBuyStrategy_stoppingCountingProcess_buy]
      calc ∑ j ∈ Finset.range (M + 1),
            (if ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ)) ≤ u then 1 else 0)
          ≤ ∑ _ ∈ Finset.range (M + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs <;> norm_num
        _ = ((M + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hP_spec' := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
    have hJP_bd := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.1 u hu
    have hD_sol := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.1 u hu
    have hJS_bd := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.1 u hu
    have hS_sol := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.2.1 u hu
    have hS_ge := hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1
    have hD0_eq : coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω = 0 := by
      have hDi : IntegrableOn (fun v ↦ coupledStateD fB fA 1 1 (1 / 2) 1 1 e τ τ
          (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP v ω) (Ioc 0 u) :=
        ((hspec.2.2 ω).2.2.2.2.2.2.1 u hu).1
      have hvoc := variationOfConstants_linear_integral_eq (a := 1) (x0 := 0) (F := fun _ ↦ 0)
        hu.1 hDi integrableOn_zero
        (fun s hs ↦ by
          have hs0T : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu.2⟩
          have hDs := (hspec.2.2 ω).2.2.2.2.2.2.2.2.2.2.1 s hs0T
          have hJ0 := (hspec.2.2 ω).2.2.2.2.2.2.2.1 s hs0T
          have hJPn' : 0 ≤ coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
              (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω := by
            rw [← (hspec.2.2 ω).1]
            exact (hspec.2.2 ω).2.2.2.1 ⟨le_rfl, zero_le_one⟩ hs0T hs0T.1
          have hJMn' : 0 ≤ coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
              (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω := by
            rw [← (hspec.2.2 ω).2.1]
            exact (hspec.2.2 ω).2.2.2.2.1 ⟨le_rfl, zero_le_one⟩ hs0T hs0T.1
          have hJdiff : coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
              (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω -
              coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
                (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω = 0 := by
            have hJ0' : coupledStateJPlus fB fA 1 1 (1 / 2) 1 1 e τ τ
                (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω +
                coupledStateJMinus fB fA 1 1 (1 / 2) 1 1 e τ τ
                  (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP s ω ≤ 0 := by
              simpa using hJ0
            linarith
          dsimp only [e] at hDs ⊢; linarith)
      rw [hvoc, monotoneExpResidual_apply]; simp
    have hmaxU : max (1 : ℝ) (1 / 100) = 1 := by norm_num
    have hcnt_le : seqCountingProcess τ u ω + seqCountingProcess τ u ω +
        stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω ≤
        2 * N u ω + ((M + 1 : ℕ) : ℝ) := by
      rw [← hN_count u hu.1 ω, h_st]
      linarith
    have hJP_le : coupledStateJP fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω ≤
        (1 / 2) * (2 * N u ω + ((M + 1 : ℕ) : ℝ)) := by
      have hsub := le_abs_self (coupledStateJP fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω)
      rw [hmaxU] at hJP_bd
      have hcnt2 : (1 / 2 : ℝ) * (seqCountingProcess τ u ω + seqCountingProcess τ u ω +
          stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω) ≤
          (1 / 2) * (2 * N u ω + ((M + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcnt_le (by positivity)
      linarith
    have hS_le : coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP u ω ≤
        1 + (2 * N u ω + ((M + 1 : ℕ) : ℝ)) := by
      have hS_all : ∀ v ∈ Icc (0 : ℝ) u,
          1 / 2 ≤ coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ
            (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP v ω :=
        fun v hv ↦ hspec.2.2 ω |>.2.2.2.2.2.2.2.2.2.2.2.2.2 v hv.1
      have hS_int_nn : 0 ≤ ∫ v in Ioc 0 u, (coupledStateS fB fA 1 1 (1 / 2) 1 1 e τ τ
          (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) γ h_ex h_ex h_stM h_stP v ω - 1 / 2) :=
        setIntegral_nonneg measurableSet_Ioc fun v hv ↦
          sub_nonneg.mpr (hS_all v ⟨hv.1.le, hv.2⟩)
      rw [hmaxU] at hJS_bd
      dsimp only [e] at hS_sol
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hP_eq_dif, hP_spec', hD0_eq]
      dsimp only [e]
      linarith
    · rw [hS_eq_dif]; exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hS_ge
    · rw [hS_eq_dif]; exact hS_le

end PumpCoupledSystem

end PumpBuyCarrier

end Papers.arxiv_2511_02518
