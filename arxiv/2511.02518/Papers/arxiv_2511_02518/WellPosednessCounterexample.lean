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

public import Papers.arxiv_2511_02518.PoissonMarketCarrier
public import Papers.arxiv_2511_02518.PumpBuyCounterexample

/-!
# Counterexamples for Unrepaired Proposition A.3, Theorem 3.1, and `q`-Domain Gaps

Formalizes two counterexamples and domain witnesses on the canonical unit-rate Poisson space
(`exists_pathwise_unit_poisson_space`, `Papers/arxiv-2511.02518/PoissonMarketCarrier.lean`):

1. **Errata Item 3 (`exists_unbounded_reducedObjective_on_admissible`)**:
   Using the genuinely coupled `coupledState*` system `pumpControlledSystem`
   (`Papers/arxiv-2511.02518/PumpBuyCounterexample.lean`) driven by exogenous unit-rate Poisson
   arrivals `(N, τ)` and gapped order-book densities `(gapDensityBid, gapDensityAsk)` with
   `c = 0`, `η = 1`, `i = 1`, and `φ = ProbabilityTheory.callPayoff 2`, the sequence
   `γSeq M = pumpBuyStrategy Ω (M + 1)` satisfies Definition 2.2 (`IsAdmissibleStrategy`),
   `IsDynamicallyAdmissibleBidSizes`,
   `IsOptionFlowIntegrable`, and the non-oracle `IsControlledMarketSystem`, together with
   Assumptions 2.1–2.6, while both `reducedObjective` and `controlledObjective` diverge to `+∞`
   as `M → ∞`.
2. **Errata Item 5 (`isAdmissibleStrategy_eq_empty_of_le_neg_totalLiquidityAsk`,
   `exists_empty_admissibleSet_and_unbounded_invLiquidityAsk_of_q_domain_gap`)**:
   For `q ≤ -totalLiquidityAsk fA`, `{γ | IsAdmissibleStrategy ... q γ} = ∅` (whereas Theorem 3.1
   and Proposition A.2 state bounds for all `q ∈ ℝ`), and for `q > totalLiquidityAsk fA`, `|q|`
   exceeds the finite ask-book domain `[0, Φ_A(+∞)]` used in `main.tex:1815` (`eq:PA-ub`), while
   `valueFunction_wellPosed_bounds` holds across `-totalLiquidityAsk fA < q`.

## Main declarations

- **Proposition A.3 / Theorem 3.1 (`c = 0`) counterexample**:
  `exists_unbounded_reducedObjective_on_admissible`.
- **Admissible `q`-domain boundary & `P_A(·, |q|)` gap witnesses**:
  `isAdmissibleStrategy_eq_empty_of_le_neg_totalLiquidityAsk`,
  `exists_empty_admissibleSet_and_unbounded_invLiquidityAsk_of_q_domain_gap`.

## Source correspondence

- `\label{DEF:admissible_strategies}` (`main.tex` lines 398–415):
  `isAdmissibleStrategy_eq_empty_of_le_neg_totalLiquidityAsk`.
- `\label{TH:market_making_well_posedness_single}`,
  `\label{PROP:market_making_lower_bound_value_function}`,
  `\label{PROP:market_making_upper_bound_value_function}` (`main.tex` lines 754–764,
  1790–1919): `exists_unbounded_reducedObjective_on_admissible`,
  `exists_empty_admissibleSet_and_unbounded_invLiquidityAsk_of_q_domain_gap`.

## Formalization notes

See `README.md#formalization-notes` Items 3 and 5.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section UnboundedObjectiveCounterexample

private lemma pumpBuyStrategy_moments_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ) :
    let γ := pumpBuyStrategy Ω (M + 1)
    let H1Bar : ℝ := ((M + 1 : ℕ) : ℝ)
    let H2Bar : ℝ := ((M + 1 : ℕ) : ℝ) ^ 2
    0 ≤ H1Bar ∧ 0 ≤ H2Bar ∧
    (∀ s ∈ Icc (0 : ℝ) 1, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) := by
  intro γ H1Bar H2Bar
  have hH1 : 0 ≤ H1Bar := Nat.cast_nonneg (M + 1)
  have hH2 : 0 ≤ H2Bar := sq_nonneg H1Bar
  refine ⟨hH1, hH2, ?_, ?_, ?_, ?_⟩
  · intro s _
    have hs0 : stoppingCountingProcess γ.sellTimes s = 0 := funext fun ω ↦ by simp [γ]
    rw [hs0, Pi.zero_def, integral_zero]
    exact ⟨integrable_zero Ω ℝ μ, hH1⟩
  · intro s _
    let C : ℝ := ∑ j ∈ Finset.range (M + 1),
      if ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ)) ≤ s then (1 : ℝ) else 0
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hC_le : C ≤ H1Bar := by
      calc C ≤ ∑ _ ∈ Finset.range (M + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = H1Bar := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hconst : stoppingCountingProcess γ.buyTimes s = fun _ ↦ C := funext fun ω ↦ by
      rw [show γ = pumpBuyStrategy Ω (M + 1) from rfl]
      exact pumpBuyStrategy_stoppingCountingProcess_buy Ω (M + 1) s ω
    rw [hconst, integral_const, probReal_univ, one_smul]
    exact ⟨integrable_const C, hC_le⟩
  · intro s _
    have hs0 : stoppingCountingProcess γ.sellTimes s = 0 := funext fun ω ↦ by simp [γ]
    have hs2 : (fun ω : Ω ↦ (stoppingCountingProcess γ.sellTimes s ω) ^ 2) = 0 := by
      rw [hs0]; ext ω; simp
    rw [hs2, hs0, Pi.zero_def, integral_zero]
    exact ⟨MemLp.zero, hH2⟩
  · intro s _
    let C : ℝ := ∑ j ∈ Finset.range (M + 1),
      if ((j : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ)) ≤ s then (1 : ℝ) else 0
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hC_le : C ≤ H1Bar := by
      calc C ≤ ∑ _ ∈ Finset.range (M + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = H1Bar := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hconst : stoppingCountingProcess γ.buyTimes s = fun _ ↦ C := funext fun ω ↦ by
      rw [show γ = pumpBuyStrategy Ω (M + 1) from rfl]
      exact pumpBuyStrategy_stoppingCountingProcess_buy Ω (M + 1) s ω
    have hconst2 : (fun ω : Ω ↦ (stoppingCountingProcess γ.buyTimes s ω) ^ 2) = fun _ ↦ C ^ 2 := by
      rw [hconst]
    rw [hconst2, hconst, integral_const, probReal_univ, one_smul]
    exact ⟨memLp_const C, pow_le_pow_left₀ hC_nn hC_le 2⟩

/-- **Counterexample to unrepaired Proposition A.3 and Theorem 3.1 (`c = 0`)**:
On the canonical unit-rate Poisson probability space `(Ω, m, μ, ℱ)` from
`exists_pathwise_unit_poisson_space`, with admissible gapped order-book densities
`(gapDensityBid, gapDensityAsk)` (`U_B = 1 / 100`, `U_A = 1`, `Φ_A(+∞) = 1 / 2`), `c = 0`,
`η = 1`, `i = 1`, `e = ⟨2, 0, 1, 1, 1⟩`, genuinely coupled `coupledState*` dynamics driven by
exogenous Poisson arrivals `N`, and `γSeq M = pumpBuyStrategy Ω (M + 1)`, every standing
assumption (Assumptions 2.1–2.6, Definition 2.2, `IsDynamicallyAdmissibleBidSizes`,
`IsOptionFlowIntegrable`, and non-oracle `IsControlledMarketSystem`) holds across all `M : ℕ`,
while both `reducedObjective` and `controlledObjective` diverge to `+∞` as `M → ∞`. -/
theorem exists_unbounded_reducedObjective_on_admissible :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ m),
      let fB := gapDensityBid
      let fA := gapDensityAsk
      let φ := ProbabilityTheory.callPayoff 2
      let b : ℝ → MarketState → ℝ := fun _ _ ↦ 1
      let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
      let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
      let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
      let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
      let e : MarketState := ⟨2, 0, 1, 1, 1⟩
      ∃ (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
        (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
        (γSeq : ℕ → OptionUnderlyingStrategy Ω),
        let E := fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ')
        IsAdmissibleOrderBook fB fA (1 / 100) 1 ∧
        IsSubcriticalHawkes 1 0 1 0 ∧
        IsLinearGrowthRefPrice b 1 1 ∧
        IsAdmissibleOptionIntensities lamB lamA b 1 1 1 2 ∧
        IsLinearGrowthPayoff φ 2 ∧
        IsQuadraticGrowthPenalty g 1 (1 / 100) ∧
        IsQuadraticGrowthPenalty h 1 (1 / 100) ∧
        -(totalLiquidityAsk fA) < (0 : ℝ) ∧
        (0 : ℝ) ≤ totalLiquidityAsk fA ∧
        (∀ M : ℕ, IsAdmissibleStrategy ℱ μ fB fA 1 e.p e.s 0 (γSeq M)) ∧
        (∀ M : ℕ, IsDynamicallyAdmissibleBidSizes fB (P (γSeq M)) (S (γSeq M)) (γSeq M) 0 1) ∧
        (∀ M : ℕ, IsOptionFlowIntegrable μ lamB lamA (E (γSeq M)) (γSeq M) 0 1) ∧
        (∀ M : ℕ, IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          1 0 1 1 0 1 (1 / 100) 1 1 1 (1 / 2) 1 0 0 1 0 1 e
          P D S lamMinus lamPlus NMinus NPlus Nb Na
          τMinus τPlus markMinus markPlus τb τa (γSeq M)) ∧
        Tendsto (fun M : ℕ ↦ reducedObjective μ fB fA φ lamB lamA g h 0 0 1 P S E Nb Na
          (γSeq M) 0 1) atTop atTop ∧
        (∀ x : ℝ, Tendsto (fun M : ℕ ↦ controlledObjective μ fB fA φ g h x 0 0 1 τb τa P S E
          Nb Na (γSeq M) 0 1) atTop atTop) := by
  obtain ⟨Ω, m, hnt, μ, hprob, ℱ, N, τ, hτ_ord, hτ0, hN_count, hN_int, _, hτ_meas⟩ :=
    exists_pathwise_unit_poisson_space
  obtain ⟨P, D, S, lamM, lamP, NM, NP, Nb, Na, τM, τP, mM, mP, τb, τa,
      hsys_all, hP_lb, hPS_up, hNbNa⟩ :=
    pumpControlledSystem (ℱ := ℱ) (μ := μ) hτ_ord hτ0 hN_count hN_int hτ_meas
  refine ⟨Ω, m, hnt, μ, hprob, ℱ, ?_⟩
  dsimp only
  let fB := gapDensityBid
  let fA := gapDensityAsk
  let φ := ProbabilityTheory.callPayoff 2
  let b : ℝ → MarketState → ℝ := fun _ _ ↦ 1
  let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
  let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
  let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
  let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
  let e : MarketState := ⟨2, 0, 1, 1, 1⟩
  let γSeq : ℕ → OptionUnderlyingStrategy Ω := fun M ↦ pumpBuyStrategy Ω (M + 1)
  let E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState :=
    fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamM γ') (lamP γ')
  refine ⟨P, D, S, lamM, lamP, NM, NP, Nb, Na, τM, τP, mM, mP, τb, τa, γSeq, ?_⟩
  have hbook := isAdmissibleOrderBook_gapDensity
  have htotA : totalLiquidityAsk fA = 1 / 2 := totalLiquidityAsk_gapDensityAsk
  have hHawkes : IsSubcriticalHawkes 1 0 1 0 := by rw [isSubcriticalHawkes_iff]; norm_num
  have hb : IsLinearGrowthRefPrice b 1 1 := by
    rw [isLinearGrowthRefPrice_iff]
    refine ⟨by norm_num, fun _ _ e' _ ↦ ⟨by norm_num, ?_⟩⟩
    linarith [e'.l1Norm_nonneg]
  have hlam : IsAdmissibleOptionIntensities lamB lamA b 1 1 1 2 := by
    rw [isAdmissibleOptionIntensities_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ _ α _ _ _ e' _ ↦ ?_⟩
    dsimp only [lamB, lamA, b]
    by_cases hα1 : α ≤ 1
    · simp only [hα1, ↓reduceIte]
      refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, ?_⟩
      linarith [e'.l1Norm_nonneg]
    · simp only [hα1, ↓reduceIte]
      refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, ?_⟩
      linarith [e'.l1Norm_nonneg]
  have hφ : IsLinearGrowthPayoff φ 2 := by
    have hcall := isLinearGrowthPayoff_callPayoff 2
    have hmax : max (1 : ℝ) |(2 : ℝ)| = 2 := by norm_num
    rwa [hmax] at hcall
  have hg : IsQuadraticGrowthPenalty g 1 (1 / 100) := by
    rw [isQuadraticGrowthPenalty_iff]
    refine ⟨by norm_num, fun _ _ q' i' e' ↦ ⟨by positivity, ?_⟩⟩
    dsimp only [g]; linarith [sq_nonneg (i' : ℝ), e'.sqNorm_nonneg]
  have hh : IsQuadraticGrowthPenalty h 1 (1 / 100) := by
    rw [isQuadraticGrowthPenalty_iff]
    refine ⟨by norm_num, fun _ _ q' i' e' ↦ ⟨by positivity, ?_⟩⟩
    dsimp only [h]; linarith [sq_nonneg q', e'.sqNorm_nonneg]
  have hN1_mom := boundedIntensity_counting_moments (ℱ := ℱ) (μ := μ) (N := N)
    (r := fun _ _ ↦ (1 : ℝ)) (τ := τ) (T := 1) (lamBar := 1) (u := 1)
    ⟨zero_le_one, le_rfl⟩ zero_le_one hN_int hτ_ord hτ0 hN_count (fun _ _ _ ↦ le_rfl)
  have hN1_int : Integrable (N 1) μ := hN1_mom.2.1.integrable one_le_two
  have hN1_E : ∫ ω, N 1 ω ∂μ ≤ 1 := by linarith only [hN1_mom.1]
  have hN_mono : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → ∀ ω, N v ω ≤ N 1 ω := fun {v} hv ω ↦ by
    rw [hN_count v hv.1 ω, hN_count 1 zero_le_one ω,
      seqCountingProcess_eq_epochCount (hτ_ord ω) v,
      seqCountingProcess_eq_epochCount (hτ_ord ω) 1]
    exact_mod_cast epochCount_mono (hτ_ord ω) hv.2
  have hN1_nn : ∀ ω, 0 ≤ N 1 ω := fun ω ↦ by
    rw [hN_count 1 zero_le_one ω, seqCountingProcess_eq_epochCount (hτ_ord ω) 1]
    positivity
  have hI_eq (M : ℕ) (u : ℝ) (ω : Ω) :
      optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω = 1 := by
    rw [(hNbNa (γSeq M)).1, (hNbNa (γSeq M)).2, optionInventoryInt_apply, add_sub_cancel_right]
  have hpay_ge (M : ℕ) (ω : Ω) :
      ((M + 1 : ℕ) : ℝ) / 4 - 3 - (101 / 200) * N 1 ω ≤
        reducedPathPayoff fB fA φ lamB lamA g h 0 0 1 (P (γSeq M)) (S (γSeq M))
          (E (γSeq M)) (Nb (γSeq M)) (Na (γSeq M)) (γSeq M) 0 1 ω := by
    have hadm_m := hsys_all M
    have hsys := hadm_m.2.2.2
    have hflow0 : (∫ u in Ioc (0 : ℝ) 1,
        ((γSeq M).alpha u ω * lamA u ((γSeq M).alpha u ω) ((γSeq M).beta u ω)
          (E (γSeq M) u ω) -
        (γSeq M).beta u ω * lamB u ((γSeq M).alpha u ω) ((γSeq M).beta u ω)
          (E (γSeq M) u ω))) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
      dsimp only [γSeq]; simp
    have hsell0 : stoppingSumFrom (γSeq M).sellTimes (fun k ω' ↦
        execRevenueBid fB
          (preJumpBestBid (P (γSeq M)) (S (γSeq M)) ((γSeq M).sellTimes k ω').untopA ω')
          ((γSeq M).sellSizes k ω') - 0) 0 1 ω = 0 := by
      rw [stoppingSumFrom_eq_sum_range_of_gt (M := 0) (fun k _ ↦ by
        rw [show (γSeq M).sellTimes k ω = ⊤ from
          pumpBuyStrategy_sellTimes_eq_top Ω (M + 1) k ω]
        exact WithTop.coe_lt_top 1)]
      simp
    have hbuy_ge : -(2 + (1 / 2) * N 1 ω) ≤ stoppingSumFrom (γSeq M).buyTimes (fun j ω' ↦
        -execCostAsk fA
          (preJumpBestAsk (P (γSeq M)) (S (γSeq M)) ((γSeq M).buyTimes j ω').untopA ω')
          ((γSeq M).buySizes j ω') - 0) 0 1 ω := by
      rw [stoppingSumFrom_eq_sum_range_of_gt (M := M + 1) (fun j hj ↦ by
        rw [show (γSeq M).buyTimes j ω = ⊤ from pumpBuyStrategy_buyTimes_of_ge hj ω]
        exact WithTop.coe_lt_top 1)]
      have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
      have hterm_ge : ∀ j ∈ Finset.range (M + 1),
          -((7 / 2 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ)) * (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2))) ≤
            if ((0 : ℝ) : WithTop ℝ) ≤ (γSeq M).buyTimes j ω ∧
                (γSeq M).buyTimes j ω ≤ ((1 : ℝ) : WithTop ℝ)
            then -execCostAsk fA
              (preJumpBestAsk (P (γSeq M)) (S (γSeq M)) ((γSeq M).buyTimes j ω).untopA ω)
              ((γSeq M).buySizes j ω) - 0
            else 0 := by
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        split_ifs with hact
        · set tj : ℝ := ((γSeq M).buyTimes j ω).untopA
          have hbt : (γSeq M).buyTimes j ω = (pumpStepTime M j : WithTop ℝ) := by
            rw [pumpStepTime_apply]; exact pumpBuyStrategy_buyTimes_of_lt hjlt ω
          have htj_eq : tj = pumpStepTime M j := by
            dsimp only [tj]
            rw [hbt, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          have htj_pos : 0 < tj := by rw [htj_eq, pumpStepTime_apply]; positivity
          have htj_le1 : tj ≤ 1 := by
            rw [htj_eq, pumpStepTime_apply]
            have hj1 : (j : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hjlt
            rw [div_le_one (by positivity)]
            linarith
          have hP_le : Function.leftLim (fun v ↦ P (γSeq M) v ω) tj ≤
              2 + N 1 ω + (1 / 2) * ((M + 1 : ℕ) : ℝ) := by
            refine leftLim_le_of_le_on_Ico htj_pos (fun v hv ↦ ?_) ?_
            · have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le.trans htj_le1⟩
              have hP_u := (hPS_up M v hv01 ω).1
              have hN_v := hN_mono hv01 ω
              linarith only [hP_u, hN_v]
            · have htj01 : tj ∈ Icc (0 : ℝ) 1 := ⟨htj_pos.le, htj_le1⟩
              have hP_u := (hPS_up M tj htj01 ω).1
              have hN_t := hN_mono htj01 ω
              linarith only [hP_u, hN_t]
          have hS_le : Function.leftLim (fun v ↦ S (γSeq M) v ω) tj ≤
              1 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ) := by
            refine leftLim_le_of_le_on_Ico htj_pos (fun v hv ↦ ?_) ?_
            · have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le.trans htj_le1⟩
              have hS_u := (hPS_up M v hv01 ω).2.2
              have hN_v := hN_mono hv01 ω
              linarith only [hS_u, hN_v]
            · have htj01 : tj ∈ Icc (0 : ℝ) 1 := ⟨htj_pos.le, htj_le1⟩
              have hS_u := (hPS_up M tj htj01 ω).2.2
              have hN_t := hN_mono htj01 ω
              linarith only [hS_u, hN_t]
          have ha_le : preJumpBestAsk (P (γSeq M)) (S (γSeq M)) tj ω + 1 ≤
              7 / 2 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ) := by
            rw [preJumpBestAsk_apply, bestAsk_apply]
            linarith only [hP_le, hS_le]
          have hξ_eq : (γSeq M).buySizes j ω = 1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2) :=
            pumpBuyStrategy_buySizes_of_lt hjlt ω
          have hξ_mem : (γSeq M).buySizes j ω ∈ Icc 0 (totalLiquidityAsk fA) := by
            rw [hξ_eq]; exact pumpBuySize_mem_Icc M
          have hcost := execCostAsk_le_add_mul hbook hξ_mem.1 hξ_mem.2
            (a := preJumpBestAsk (P (γSeq M)) (S (γSeq M)) tj ω)
          have hcost' : execCostAsk fA (preJumpBestAsk (P (γSeq M)) (S (γSeq M)) tj ω)
              ((γSeq M).buySizes j ω) ≤
              (7 / 2 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ)) * (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) := by
            calc execCostAsk fA (preJumpBestAsk (P (γSeq M)) (S (γSeq M)) tj ω)
                  ((γSeq M).buySizes j ω)
                ≤ (preJumpBestAsk (P (γSeq M)) (S (γSeq M)) tj ω + 1) *
                    (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) := by
                  rw [← hξ_eq]; exact hcost
              _ ≤ (7 / 2 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ)) *
                    (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right ha_le (by positivity)
          linarith only [hcost']
        · have hnn : 0 ≤ (7 / 2 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ)) *
              (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)) := by
            have := hN1_nn ω; positivity
          linarith only [hnn]
      have hsum_ge := Finset.sum_le_sum hterm_ge
      have hsum_eq :
          (∑ _ ∈ Finset.range (M + 1),
            -((7 / 2 + 2 * N 1 ω + ((M + 1 : ℕ) : ℝ)) * (1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2)))) =
            -((7 / 2 + 2 * N 1 ω) / (4 * ((M + 1 : ℕ) : ℝ)) + 1 / 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hM1_pos.ne']
      have hM1_ge1 : (1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
      have hN1_w := hN1_nn ω
      have hdiv_le : (7 / 2 + 2 * N 1 ω) / (4 * ((M + 1 : ℕ) : ℝ)) ≤
          (7 / 2 + 2 * N 1 ω) / 4 := by
        refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
        linarith only [hM1_ge1]
      linarith only [hsum_ge, hsum_eq, hdiv_le]
    have hliq_ge : ((M + 1 : ℕ) : ℝ) / 4 - (1 / 200) * N 1 ω ≤
        liquidationValue fB fA φ (underlyingInventoryProcess 0 (γSeq M) 0 1 ω)
          (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 1 ω)
          (P (γSeq M) 1 ω) (S (γSeq M) 1 ω) := by
      have hqb := pumpBuyStrategy_underlyingInventoryProcess_bounds (M := M) (u := 1) ω
      have hq_nn : 0 ≤ underlyingInventoryProcess 0 (γSeq M) 0 1 ω := hqb.1
      rw [liquidationValue_of_nonneg fB fA φ hq_nn, hI_eq M 1 ω, Int.cast_one, one_mul]
      have hb1_nn : 0 ≤ bestBid (P (γSeq M) 1 ω) (S (γSeq M) 1 ω) :=
        (hsys.quotes_nonneg zero_le_one zero_le_one (by norm_num) ⟨zero_le_one, le_rfl⟩ ω).1
      have hrev_nn : 0 ≤ execRevenueBid fB (bestBid (P (γSeq M) 1 ω) (S (γSeq M) 1 ω))
          (min (underlyingInventoryProcess 0 (γSeq M) 0 1 ω)
            (cumLiquidityBid fB (bestBid (P (γSeq M) 1 ω) (S (γSeq M) 1 ω)))) :=
        execRevenueBid_nonneg hbook.integrable hb1_nn
          ⟨le_min hq_nn (cumLiquidityBid_nonneg hbook.integrable _), min_le_right _ _⟩
      have hP1 := hP_lb M 1 ⟨by norm_num, le_rfl⟩ ω
      have hcall_ge : ((M + 1 : ℕ) : ℝ) / 4 - (1 / 200) * N 1 ω ≤ φ (P (γSeq M) 1 ω) := by
        dsimp only [φ]; rw [ProbabilityTheory.callPayoff_apply]
        exact (by linarith only [hP1] :
          ((M + 1 : ℕ) : ℝ) / 4 - (1 / 200) * N 1 ω ≤ P (γSeq M) 1 ω - 2).trans (le_max_left _ _)
      linarith only [hrev_nn, hcall_ge]
    have hpen_le : ∫ u in Ioc (0 : ℝ) 1,
        (g u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
          (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω) +
        h u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
          (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω)) ≤ 1 := by
      have hm_mom := pumpBuyStrategy_moments_le (μ := μ) M
      have hpen_ae := (hsys.penalty_integrable ⟨le_rfl, zero_le_one⟩ hHawkes zero_le_one zero_le_one
        one_pos one_pos (by norm_num) hlam hg hh hadm_m.1 hm_mom.1 hm_mom.2.1
        hm_mom.2.2.1 hm_mom.2.2.2.1 hm_mom.2.2.2.2.1 hm_mom.2.2.2.2.2).2
      have hpt_le : ∀ u ∈ Ioc (0 : ℝ) 1,
          g u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
            (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω) +
          h u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
            (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω) ≤ 1 := by
        intro u _
        rw [hI_eq M u ω]
        dsimp only [g, h]
        have hqb := pumpBuyStrategy_underlyingInventoryProcess_bounds (M := M) (u := u) ω
        have hq2 : (underlyingInventoryProcess 0 (γSeq M) 0 u ω) ^ 2 ≤ 1 := by
          change (underlyingInventoryProcess 0 (pumpBuyStrategy Ω (M + 1)) 0 u ω) ^ 2 ≤ 1
          nlinarith [hqb.1, hqb.2]
        linarith only [hq2]
      have hpen_on : IntegrableOn (fun u ↦
          g u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
            (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω) +
          h u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
            (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω))
          (Ioc 0 1) := by
        have hcongr : EqOn (fun u ↦
            g u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
              (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω) +
            h u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
              (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω))
            (fun u ↦ (1 / 100 : ℝ) * (underlyingInventoryProcess 0 (γSeq M) 0 u ω) ^ 2 +
              (1 / 100 : ℝ)) (Ioc 0 1) := fun u _ ↦ by
          dsimp only; rw [hI_eq M u ω]; dsimp only [g, h]; norm_num
        have hq_meas : Measurable (fun u ↦ underlyingInventoryProcess 0 (γSeq M) 0 u ω) := by
          have heq : (fun u ↦ underlyingInventoryProcess 0 (γSeq M) 0 u ω) =
              fun u ↦ ∑ j ∈ Finset.range (M + 1),
                if pumpStepTime M j ≤ u then 1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2) else 0 := by
            ext u
            rw [show γSeq M = pumpBuyStrategy Ω (M + 1) from rfl,
              underlyingInventoryProcess_apply,
              stoppingSumFrom_eq_sum_range_of_gt (M := 0) (fun k _ ↦ by
                rw [pumpBuyStrategy_sellTimes_eq_top]; exact WithTop.coe_lt_top _),
              Finset.range_zero, Finset.sum_empty, sub_zero, zero_add,
              stoppingSumFrom_eq_sum_range_of_gt (M := M + 1) (fun j hj ↦ by
                rw [pumpBuyStrategy_buyTimes_of_ge hj]; exact WithTop.coe_lt_top _)]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjlt := Finset.mem_range.mp hj
            have h0le : (0 : WithTop ℝ) ≤ (pumpStepTime M j : WithTop ℝ) :=
              WithTop.coe_le_coe.mpr (by rw [pumpStepTime_apply]; positivity)
            rw [pumpBuyStrategy_buyTimes_of_lt hjlt ω, pumpBuyStrategy_buySizes_of_lt hjlt ω,
              ← pumpStepTime_apply M j]
            change (if (0 : WithTop ℝ) ≤ (pumpStepTime M j : WithTop ℝ) ∧
                (pumpStepTime M j : WithTop ℝ) ≤ (u : WithTop ℝ) then
                1 / (4 * ((M + 1 : ℕ) : ℝ) ^ 2) else 0) = _
            simp only [h0le, true_and, WithTop.coe_le_coe]
          rw [heq]
          exact Finset.measurable_sum _ fun _ _ ↦
            Measurable.ite (measurableSet_le measurable_const measurable_id)
              measurable_const measurable_const
        have hmeas : AEStronglyMeasurable (fun u ↦ (1 / 100 : ℝ) *
            (underlyingInventoryProcess 0 (γSeq M) 0 u ω) ^ 2 + (1 / 100 : ℝ))
            (volume.restrict (Ioc 0 1)) :=
          ((measurable_const.mul (hq_meas.pow_const 2)).add measurable_const).aestronglyMeasurable
        have hdom_int : IntegrableOn (fun u ↦ (1 / 100 : ℝ) *
            (underlyingInventoryProcess 0 (γSeq M) 0 u ω) ^ 2 + (1 / 100 : ℝ)) (Ioc 0 1) := by
          refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono' hmeas ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ ?_
          have hqb := pumpBuyStrategy_underlyingInventoryProcess_bounds (M := M) (u := u) ω
          have hq2 : (underlyingInventoryProcess 0 (γSeq M) 0 u ω) ^ 2 ≤ 1 := by
            change (underlyingInventoryProcess 0 (pumpBuyStrategy Ω (M + 1)) 0 u ω) ^ 2 ≤ 1
            nlinarith [hqb.1, hqb.2]
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith only [hq2]
        exact hdom_int.congr_fun hcongr.symm measurableSet_Ioc
      calc ∫ u in Ioc (0 : ℝ) 1,
            (g u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
              (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω) +
            h u (underlyingInventoryProcess 0 (γSeq M) 0 u ω)
              (optionInventoryInt 1 (Nb (γSeq M)) (Na (γSeq M)) 0 u ω) (E (γSeq M) u ω))
          ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
            setIntegral_mono_on hpen_on (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc hpt_le
        _ = 1 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring
    rw [reducedPathPayoff_apply, underlyingImpulseCash_apply, hflow0, hsell0]
    linarith only [hbuy_ge, hliq_ge, hpen_le]
  have hobj_lb (M : ℕ) :
      ((M + 1 : ℕ) : ℝ) / 4 - 4 ≤
        reducedObjective μ fB fA φ lamB lamA g h 0 0 1 P S E Nb Na (γSeq M) 0 1 := by
    have hm_mom := pumpBuyStrategy_moments_le (μ := μ) M
    have hadm_m := hsys_all M
    have hpay_int := hadm_m.2.2.2.payoff_integrable ⟨le_rfl, zero_le_one⟩ hHawkes
      zero_le_one zero_le_one one_pos one_pos (by norm_num) hlam hφ hg hh hadm_m.1
      hadm_m.2.2.1 hm_mom.1 hm_mom.2.1 hm_mom.2.2.1 hm_mom.2.2.2.1 hm_mom.2.2.2.2.1
      hm_mom.2.2.2.2.2
    have hlb_int : Integrable (fun ω ↦ ((M + 1 : ℕ) : ℝ) / 4 - 3 - (101 / 200) * N 1 ω) μ :=
      (integrable_const _).sub (hN1_int.const_mul (101 / 200))
    have hmono := integral_mono hlb_int hpay_int (hpay_ge M)
    have hlb_eval : ∫ ω, (((M + 1 : ℕ) : ℝ) / 4 - 3 - (101 / 200) * N 1 ω) ∂μ =
        ((M + 1 : ℕ) : ℝ) / 4 - 3 - (101 / 200) * ∫ ω, N 1 ω ∂μ := by
      rw [integral_sub (integrable_const _) (hN1_int.const_mul (101 / 200)), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    rw [reducedObjective_apply]
    linarith only [hmono, hlb_eval, hN1_E]
  have htend_red : Tendsto (fun M : ℕ ↦ reducedObjective μ fB fA φ lamB lamA g h 0 0 1 P S E
      Nb Na (γSeq M) 0 1) atTop atTop := by
    have hlin : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / 4 - 4) atTop atTop := by
      have h1 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / 4) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
      simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg] using h1.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hobj_lb hlin
  have htend_ctrl (x : ℝ) : Tendsto (fun M : ℕ ↦ controlledObjective μ fB fA φ g h x 0 0 1
      τb τa P S E Nb Na (γSeq M) 0 1) atTop atTop := by
    have heq (M : ℕ) :
        controlledObjective μ fB fA φ g h x 0 0 1 τb τa P S E Nb Na (γSeq M) 0 1 =
          x + reducedObjective μ fB fA φ lamB lamA g h 0 0 1 P S E Nb Na (γSeq M) 0 1 := by
      have hm_mom := pumpBuyStrategy_moments_le (μ := μ) M
      have hadm_m := hsys_all M
      exact hadm_m.2.2.2.controlledObjective_eq_add_reducedObjective x ⟨le_rfl, zero_le_one⟩
        hHawkes zero_le_one zero_le_one one_pos one_pos (by norm_num) hlam hφ hg hh
        hadm_m.1 hadm_m.2.2.1 hm_mom.1 hm_mom.2.1 hm_mom.2.2.1 hm_mom.2.2.2.1
        hm_mom.2.2.2.2.1 hm_mom.2.2.2.2.2
    simp_rw [heq]
    exact tendsto_const_nhds.add_atTop htend_red
  exact ⟨hbook, hHawkes, hb, hlam, hφ, hg, hh,
    by rw [htotA]; norm_num, by rw [htotA]; norm_num,
    fun M ↦ (hsys_all M).1, fun M ↦ (hsys_all M).2.1, fun M ↦ (hsys_all M).2.2.1,
    fun M ↦ (hsys_all M).2.2.2, htend_red, htend_ctrl⟩

end UnboundedObjectiveCounterexample

section AdmissibleDomainWitnesses

/-- Whenever `q ≤ -totalLiquidityAsk fA` (`main.tex` Def. 2.2 line 411), no strategy can satisfy
the coverability constraint `q - γ.sellSizes 0 ω > -totalLiquidityAsk fA` with `γ.sellSizes 0 ω ≥
0`, so `IsAdmissibleStrategy` is empty (`𝒜(p, s, q) = ∅`). -/
theorem isAdmissibleStrategy_eq_empty_of_le_neg_totalLiquidityAsk
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [Nonempty Ω]
    (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (fB fA : ℝ → ℝ) (T p s q : ℝ)
    (hq : q ≤ -totalLiquidityAsk fA) :
    {γ : OptionUnderlyingStrategy Ω | IsAdmissibleStrategy ℱ μ fB fA T p s q γ} = ∅ := by
  ext γ
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hγ
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  have hcov := (isAdmissibleStrategy_iff.mp hγ).2.2.2.2.2.2.2.2.2.1 0 ω
  linarith only [hcov.1, hcov.2.2, hq]

/-- **Errata Item 5 witness (`main.tex` lines 411, 757, 1792, 1815)**:
On the canonical unit-rate Poisson space (`exists_pathwise_unit_poisson_space`) with admissible
linear order book `(linearDensityBid 1 (1 / 2), linearDensityAsk 1 (1 / 2))` (`Φ_A(+∞) = 1 / 2`):
1. At `q = -(1 / 2) = -Φ_A(+∞)` and `q = -1 < -Φ_A(+∞)`, both `{γ | IsAdmissibleStrategy ...}`
   and `controlledBoundedAdmissibleSet ...` are empty (`= ∅`), contradicting the unqualified claim
   for all `q ∈ ℝ` (`main.tex:757, 1792`) and Proposition A.2's existence of an admissible
   passive strategy.
2. At `q = 1 > Φ_A(+∞)`, `{x : ℝ | 0 ≤ x ∧ |q| ≤ cumLiquidityAsk fA x} = ∅` (so `|q|` lies
   outside the finite generalized-inverse domain `[0, Φ_A(+∞)]` used in `main.tex:1815` to bound
   `P_A(·, |q|)`), whereas the repaired `valueFunction_wellPosed_bounds` holds across all
   `-Φ_A(+∞) < q` (`exists_wellPosed_bounds_witness`). -/
theorem exists_empty_admissibleSet_and_unbounded_invLiquidityAsk_of_q_domain_gap :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nonempty Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ m),
      let fB := linearDensityBid 1 (1 / 2)
      let fA := linearDensityAsk 1 (1 / 2)
      let φ := ProbabilityTheory.callPayoff 2
      let lamB : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ _ _ _ ↦ 1
      let lamA : ℝ → ℝ → ℝ → MarketState → ℝ := fun _ α _ _ ↦ if α ≤ 1 then 1 else 0
      let g : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ q _ _ ↦ (1 / 100) * q ^ 2
      let h : ℝ → ℝ → ℤ → MarketState → ℝ := fun _ _ i _ ↦ (1 / 100) * (i : ℝ) ^ 2
      let e : MarketState := ⟨2, 0, 1, 1, 1⟩
      ∃ (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
        (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ),
        IsAdmissibleOrderBook fB fA (1 / 2) (1 / 2) ∧
        totalLiquidityAsk fA = 1 / 2 ∧
        (∀ q ≤ -(1 / 2 : ℝ),
          {γ : OptionUnderlyingStrategy Ω | IsAdmissibleStrategy ℱ μ fB fA 1 e.p e.s q γ} = ∅ ∧
          controlledBoundedAdmissibleSet ℱ μ fB fA φ lamB lamA g h
            1 0 1 1 0 1 (1 / 2) (1 / 2) 1 1 (1 / 2) 1 0 0 1 q 1 e 1 1
            P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa = ∅) ∧
        ({x : ℝ | 0 ≤ x ∧ |(1 : ℝ)| ≤ cumLiquidityAsk fA x} = ∅) := by
  obtain ⟨Ω, m, hnt, μ, hprob, ℱ, P, D, S, lamM, lamP, NM, NP, Nb, Na,
      τM, τP, mM, mP, τb, τa, hbook, _⟩ := exists_controlledMarketSystem_witness
  have hne : Nonempty Ω := Nontrivial.to_nonempty
  refine ⟨Ω, m, hne, μ, hprob, ℱ, P, D, S, lamM, lamP, NM, NP, Nb, Na,
    τM, τP, mM, mP, τb, τa, hbook, ?_, ?_, ?_⟩
  · rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
  · intro q hq
    have htotA : totalLiquidityAsk (linearDensityAsk 1 (1 / 2)) = 1 / 2 := by
      rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
    have hemp := @isAdmissibleStrategy_eq_empty_of_le_neg_totalLiquidityAsk Ω m hne ℱ μ
      (linearDensityBid 1 (1 / 2)) (linearDensityAsk 1 (1 / 2)) 1 2 1 q (by linarith)
    refine ⟨hemp, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro γ hγ
    have hmem_adm : γ ∈ {γ' : OptionUnderlyingStrategy Ω |
        IsAdmissibleStrategy ℱ μ (linearDensityBid 1 (1 / 2))
          (linearDensityAsk 1 (1 / 2)) 1 2 1 q γ'} :=
      (mem_boundedMomentAdmissibleSet_iff.mp (mem_controlledBoundedAdmissibleSet_iff.mp hγ).1).1
    rw [hemp] at hmem_adm
    exact hmem_adm
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hcum : cumLiquidityAsk (linearDensityAsk 1 (1 / 2)) x ≤ 1 / 2 := by
      have hb := (cumLiquidityAsk_bounds hbook (x := x)).2.1
      rw [totalLiquidityAsk_linearDensityAsk (by norm_num)] at hb
      linarith only [hb]
    have hx2 : (1 : ℝ) ≤ cumLiquidityAsk (linearDensityAsk 1 (1 / 2)) x := by
      have habs : |(1 : ℝ)| = 1 := abs_one
      have h2 := hx.2
      rwa [habs] at h2
    linarith only [hx2, hcum]

end AdmissibleDomainWitnesses

end Papers.arxiv_2511_02518
