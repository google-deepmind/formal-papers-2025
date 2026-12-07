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

public import Papers.arxiv_2511_02518.ControlledSystem

/-!
# Controlled Market Payoff Integrability and Proposition 2.1 Bridge

Derived `μ`-integrability of terminal liquidation value (`liquidation_integrable`), running
quadratic penalties (`penalty_integrable`), reduced and controlled pathwise payoffs
(`payoff_integrable`, `controlledPayoff_integrable`), and the non-oracle Proposition 2.1 objective
reduction (`controlledObjective_eq_add_reducedObjective`) on `IsControlledMarketSystem`, from
Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced
market impact* (`main.tex`, `arXiv:2511.02518v2`, §2.3.3 &
Appendix A.2).

## Main declarations

- **Terminal liquidation & running penalty integrability**:
  `IsControlledMarketSystem.liquidation_integrable`,
  `IsControlledMarketSystem.penalty_integrable`.
- **Payoff integrability & Proposition 2.1 bridge**:
  `IsControlledMarketSystem.payoff_integrable`,
  `IsControlledMarketSystem.controlledObjective_eq_add_reducedObjective`,
  `IsControlledMarketSystem.controlledPayoff_integrable`.

## Source correspondence

- `\label{PROP:reduction_by_cash_additivity}` (`main.tex` lines 514–532):
  `IsControlledMarketSystem.controlledObjective_eq_add_reducedObjective`.
- `\label{PROP:market_making_lower_bound_value_function}`,
  `\label{PROP:market_making_upper_bound_value_function}` (`main.tex` lines 1790–1919):
  `IsControlledMarketSystem.liquidation_integrable`, `.penalty_integrable`, `.payoff_integrable`,
  `.controlledPayoff_integrable`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section ControlledPayoffIntegrability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
  {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
  {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q : ℝ} {i : ℤ} {e : MarketState}
  {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
  {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ}
  {γ : OptionUnderlyingStrategy Ω}

private lemma underlyingInventoryProcess_abs_le
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    {u : ℝ} (hu : u ≤ T) (ω : Ω) :
    |underlyingInventoryProcess q γ t u ω| ≤
      |q| + totalLiquidityAsk fA * stoppingCountingProcess γ.buyTimes T ω +
        cumLiquidityBid fB (bestBid e.p e.s) * stoppingCountingProcess γ.sellTimes T ω := by
  have hbook := hsys.state_traj.hbook
  rw [underlyingInventoryProcess_apply]
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨_, _, _, _, _, _, _, _, _, hs_sz, hb_sz, _⟩
  have htotA_nn : 0 ≤ totalLiquidityAsk fA := totalLiquidityAsk_nonneg hbook.integrable
  have hcumB_nn : 0 ≤ cumLiquidityBid fB (bestBid e.p e.s) :=
    cumLiquidityBid_nonneg hbook.integrable _
  have hs_bd : |stoppingSumFrom γ.sellTimes γ.sellSizes t u ω| ≤
      cumLiquidityBid fB (bestBid e.p e.s) * stoppingCountingProcess γ.sellTimes T ω := by
    obtain ⟨M, hM⟩ := hsys.state_traj.h_stM ω
    rw [stoppingSumFrom_eq_sum_range_of_gt (fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hu) (hM k hk)),
      stoppingCountingProcess_eq_sum_range_of_gt hM, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases hle : γ.sellTimes k ω ≤ (T : WithTop ℝ)
    · simp only [hle, ↓reduceIte, mul_one]
      split_ifs
      · rw [abs_of_nonneg (hs_sz k ω).1]; exact (hs_sz k ω).2.1
      · rw [abs_zero]; exact hcumB_nn
    · have hne : ¬γ.sellTimes k ω ≤ (u : WithTop ℝ) := fun h' ↦
        hle (h'.trans (WithTop.coe_le_coe.mpr hu))
      simp [hle, hne]
  have hb_bd : |stoppingSumFrom γ.buyTimes γ.buySizes t u ω| ≤
      totalLiquidityAsk fA * stoppingCountingProcess γ.buyTimes T ω := by
    obtain ⟨M, hM⟩ := hsys.state_traj.h_stP ω
    rw [stoppingSumFrom_eq_sum_range_of_gt (fun j hj ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hu) (hM j hj)),
      stoppingCountingProcess_eq_sum_range_of_gt hM, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hle : γ.buyTimes j ω ≤ (T : WithTop ℝ)
    · simp only [hle, ↓reduceIte, mul_one]
      split_ifs
      · rw [abs_of_nonneg (hb_sz j ω).1]; exact (hb_sz j ω).2
      · rw [abs_zero]; exact htotA_nn
    · have hne : ¬γ.buyTimes j ω ≤ (u : WithTop ℝ) := fun h' ↦
        hle (h'.trans (WithTop.coe_le_coe.mpr hu))
      simp [hle, hne]
  have h1 := (abs_sub q (stoppingSumFrom γ.sellTimes γ.sellSizes t u ω)).trans
    (add_le_add_right hs_bd |q|)
  have h2 := abs_add_le (q - stoppingSumFrom γ.sellTimes γ.sellSizes t u ω)
    (stoppingSumFrom γ.buyTimes γ.buySizes t u ω)
  linarith only [h2, h1, hb_bd]

private lemma underlyingInventoryProcess_measurable_and_memLp [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    (hHM_T : MemLp (stoppingCountingProcess γ.sellTimes T) 2 μ)
    (hHP_T : MemLp (stoppingCountingProcess γ.buyTimes T) 2 μ)
    {u : ℝ} (hu : u ≤ T) :
    Measurable (underlyingInventoryProcess q γ t u) ∧
    MemLp (underlyingInventoryProcess q γ t u) 2 μ := by
  have hbook := hsys.state_traj.hbook
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨_, _, _, _, _, _, hfinS, _, hfinB, _⟩
  have hmeas : Measurable (underlyingInventoryProcess q γ t u) := by
    have hms := measurable_stoppingSumFrom γ.sellTimes γ.sellSizes t u
      hsys.state_traj.hsell_st hfinS
    have hmb := measurable_stoppingSumFrom γ.buyTimes γ.buySizes t u
      hsys.state_traj.hbuy_st hfinB
    have heq : underlyingInventoryProcess q γ t u = fun ω ↦ q -
        stoppingSumFrom γ.sellTimes γ.sellSizes t u ω +
        stoppingSumFrom γ.buyTimes γ.buySizes t u ω :=
      funext fun ω ↦ underlyingInventoryProcess_apply q γ t u ω
    rw [heq]; exact (measurable_const.sub hms).add hmb
  refine ⟨hmeas, ?_⟩
  refine (((memLp_const |q|).add (hHP_T.const_mul (totalLiquidityAsk fA))).add
    (hHM_T.const_mul (cumLiquidityBid fB (bestBid e.p e.s)))).mono
    hmeas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  have hnn : 0 ≤ |q| + totalLiquidityAsk fA * stoppingCountingProcess γ.buyTimes T ω +
      cumLiquidityBid fB (bestBid e.p e.s) * stoppingCountingProcess γ.sellTimes T ω := by
    have := totalLiquidityAsk_nonneg hbook.integrable
    have := cumLiquidityBid_nonneg hbook.integrable (bestBid e.p e.s)
    have := stoppingCountingProcess_nonneg γ.buyTimes T ω
    have := stoppingCountingProcess_nonneg γ.sellTimes T ω
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply, Pi.add_apply, abs_of_nonneg hnn]
  exact underlyingInventoryProcess_abs_le hsys hγ hu ω

private lemma optionIntensity_bounds_of_admissible
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ) :
    (∀ s ∈ Icc 0 T, ∀ ω,
      lamB s (γ.alpha s ω) (γ.beta s ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) s ω) ≤ lamBBar) ∧
    (∀ s ∈ Icc 0 T, ∀ ω,
      lamA s (γ.alpha s ω) (γ.beta s ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) s ω) ≤ lamABar) := by
  have hlam_pt := (isAdmissibleOptionIntensities_iff.mp hlam).2.2.2
  exact ⟨fun s hs ω ↦ (hlam_pt s hs _ (hγ.quotes_nonneg hs.1 ω).2 _ (hγ.quotes_nonneg hs.1 ω).1 _
      (hsys.state_domainValid hr hρ hδ hs ω)).2.1,
    fun s hs ω ↦ (hlam_pt s hs _ (hγ.quotes_nonneg hs.1 ω).2 _ (hγ.quotes_nonneg hs.1 ω).1 _
      (hsys.state_domainValid hr hρ hδ hs ω)).2.2.2.1⟩

/-- Derived `μ`-integrability of terminal `liquidationValue` at `T` for any `q : ℝ` (covering
both long `q ≥ 0` and short `q < 0`), assuming uniform intervention-moment bounds
`H1Bar, H2Bar ≥ 0` on `[0, T]`. -/
theorem IsControlledMarketSystem.liquidation_integrable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : t ∈ Icc 0 T) (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam Cφ : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ) (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    Integrable (fun ω ↦ liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω)) μ := by
  have hbook := hsys.state_traj.hbook
  have hT_mem : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
  have hUA_pos : 0 < UA := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).2.1
  rcases (isAdmissibleOptionIntensities_iff.mp hlam) with ⟨hlamB_pos, hlamA_pos, _, _⟩
  rcases optionIntensity_bounds_of_admissible hsys hr hρ hδ hlam hγ with ⟨hrb_le, hra_le⟩
  obtain ⟨_, _, _, _, hInv⟩ := optionInventory_moments (ℱ := ℱ) (μ := μ)
    (ht.1.trans ht.2) hlamB_pos hlamA_pos
  obtain ⟨_, hIT_L2, _, _⟩ := hInv i ht.1 ht.2 le_rfl hsys.int_opt_bid hsys.int_opt_ask
    hsys.orderly_opt_bid hsys.pos_opt_bid hsys.count_opt_bid
    hsys.orderly_opt_ask hsys.pos_opt_ask hsys.count_opt_ask hrb_le hra_le
  obtain ⟨_, _, hState2⟩ := state_moment_bounds_second (ℱ := ℱ) (μ := μ)
    (ht.1.trans ht.2) (lt_of_lt_of_le hUA_pos (le_max_left _ _)) hHawkes hμM hμP hr hρ hδ
    hsys.state_traj.hη hH1Bar hH2Bar
  obtain ⟨_, hPT_L2, _, hST_L2, _⟩ := hState2 hT_mem hsys.state_traj hHM1 hHP1 hHM2 hHP2
  obtain ⟨hQT_meas, hQT_L2⟩ := underlyingInventoryProcess_measurable_and_memLp hsys hγ
    (hHM2 T hT_mem).1 (hHP2 T hT_mem).1 le_rfl
  have hPT_m := (hsys.state_traj.pds_measurable T).1
  have hST_m := (hsys.state_traj.pds_measurable T).2.2
  have hNbT_m := ((hsys.int_opt_bid.stronglyAdapted_process T).mono (ℱ.le T)).measurable
  have hNaT_m := ((hsys.int_opt_ask.stronglyAdapted_process T).mono (ℱ.le T)).measurable
  have hNbt_m := ((hsys.int_opt_bid.stronglyAdapted_process t).mono (ℱ.le t)).measurable
  have hNat_m := ((hsys.int_opt_ask.stronglyAdapted_process t).mono (ℱ.le t)).measurable
  have hIT_m : Measurable (fun ω ↦ optionInventoryInt i (Nb γ) (Na γ) t T ω) := by
    have heq : (fun ω ↦ optionInventoryInt i (Nb γ) (Na γ) t T ω) =
        fun ω ↦ i + ⌊Nb γ T ω - Nb γ t ω⌋ - ⌊Na γ T ω - Na γ t ω⌋ :=
      funext fun ω ↦ optionInventoryInt_apply i (Nb γ) (Na γ) t T ω
    rw [heq]
    exact (measurable_const.add (Int.measurable_floor.comp (hNbT_m.sub hNbt_m))).sub
      (Int.measurable_floor.comp (hNaT_m.sub hNat_m))
  have hbT_m : Measurable (fun ω ↦ bestBid (P γ T ω) (S γ T ω)) :=
    (show (fun ω ↦ bestBid (P γ T ω) (S γ T ω)) = fun ω ↦ P γ T ω - S γ T ω / 2 from
      funext fun ω ↦ bestBid_apply (P γ T ω) (S γ T ω)) ▸ hPT_m.sub (hST_m.div_const 2)
  have haT_m : Measurable (fun ω ↦ bestAsk (P γ T ω) (S γ T ω)) :=
    (show (fun ω ↦ bestAsk (P γ T ω) (S γ T ω)) = fun ω ↦ P γ T ω + S γ T ω / 2 from
      funext fun ω ↦ bestAsk_apply (P γ T ω) (S γ T ω)) ▸ hPT_m.add (hST_m.div_const 2)
  have hcumB_m := (measurable_cumLiquidityBid hbook.integrable).comp hbT_m
  have hrev_m := measurable_execRevenueBid_comp hbook hbT_m (hQT_meas.min hcumB_m)
  have hcost_m := (measurable_execCostAsk_comp hbook haT_m hQT_meas.neg).neg
  have hliq_m : Measurable (fun ω ↦ liquidationValue fB fA φ
      (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω)) := by
    have heq : (fun ω ↦ liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
        (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω)) = fun ω ↦
        (if 0 ≤ underlyingInventoryProcess q γ t T ω then execRevenueBid fB
          (bestBid (P γ T ω) (S γ T ω)) (min (underlyingInventoryProcess q γ t T ω)
            (cumLiquidityBid fB (bestBid (P γ T ω) (S γ T ω)))) else -execCostAsk fA
          (bestAsk (P γ T ω) (S γ T ω)) (-underlyingInventoryProcess q γ t T ω)) +
        (optionInventoryInt i (Nb γ) (Na γ) t T ω : ℝ) * φ (P γ T ω) :=
      funext fun ω ↦ liquidationValue_apply fB fA φ _ _ _ _
    rw [heq]
    exact (hrev_m.ite (measurableSet_le measurable_const hQT_meas) hcost_m).add
      (((Measurable.of_discrete.comp hIT_m) :
        Measurable (fun ω ↦ (optionInventoryInt i (Nb γ) (Na γ) t T ω : ℝ))).mul
        (hsys.phi_measurable.comp hPT_m))
  have hIT_coe := optionInventoryInt_coe_eq_of_orderly ht.1 ht.2 hsys.orderly_opt_bid
    hsys.count_opt_bid hsys.orderly_opt_ask hsys.count_opt_ask i
  have hopt_T := option_payoff_L1_and_abs_bound hφ hIT_L2 hPT_L2
  have hPhiB := cumLiquidityBid_nonneg hbook.integrable UB
  have hUB_nn : 0 ≤ UB := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).1.le
  have hdom_L1 : Integrable (fun ω ↦
      ((|P γ T ω| + |S γ T ω| / 2 + UB) * cumLiquidityBid fB UB +
        (|P γ T ω| + |S γ T ω| / 2 + UA) * |underlyingInventoryProcess q γ t T ω|) +
      Cφ * (|optionInventoryProcess i (Nb γ) (Na γ) t T ω| +
        |optionInventoryProcess i (Nb γ) (Na γ) t T ω| * |P γ T ω|)) μ := by
    have h1 : Integrable (fun ω ↦
        (|P γ T ω| + |S γ T ω| / 2 + UB) * cumLiquidityBid fB UB) μ := by
      have heq : (fun ω ↦ (|P γ T ω| + |S γ T ω| / 2 + UB) * cumLiquidityBid fB UB) =
          (((fun ω ↦ ‖P γ T ω‖) + (fun ω ↦ ‖S γ T ω‖ * (2 : ℝ)⁻¹)) + fun _ ↦ UB) *
            fun _ ↦ cumLiquidityBid fB UB := by
        funext ω; simp [Real.norm_eq_abs, div_eq_mul_inv]
      rw [heq]
      exact ((((hPT_L2.integrable one_le_two).norm.add
        ((hST_L2.integrable one_le_two).norm.mul_const (2 : ℝ)⁻¹)).add
        (integrable_const UB)).mul_const _)
    have h2 : Integrable (fun ω ↦
        (|P γ T ω| + |S γ T ω| / 2 + UA) * |underlyingInventoryProcess q γ t T ω|) μ := by
      have hL2_l : MemLp (fun ω ↦ |P γ T ω| + |S γ T ω| / 2 + UA) 2 μ := by
        have heq : (fun ω ↦ |P γ T ω| + |S γ T ω| / 2 + UA) =
            ((fun ω ↦ ‖P γ T ω‖) + (fun ω ↦ ‖S γ T ω‖ * (2 : ℝ)⁻¹)) + fun _ ↦ UA := by
          funext ω; simp [Real.norm_eq_abs, div_eq_mul_inv]
        rw [heq]
        exact (hPT_L2.norm.add (hST_L2.norm.mul_const (2 : ℝ)⁻¹)).add (memLp_const UA)
      exact hL2_l.integrable_mul hQT_L2.norm
    exact (h1.add h2).add hopt_T.1
  refine hdom_L1.mono hliq_m.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  have hpay_abs := mul_payoff_abs_le hφ (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω)
  rw [hIT_coe ω] at hpay_abs
  have hb_bd : |bestBid (P γ T ω) (S γ T ω)| ≤ |P γ T ω| + |S γ T ω| / 2 := by
    rw [bestBid_apply]
    exact (abs_sub _ _).trans (by rw [abs_div, abs_two])
  have ha_bd : |bestAsk (P γ T ω) (S γ T ω)| ≤ |P γ T ω| + |S γ T ω| / 2 := by
    rw [bestAsk_apply]
    exact (abs_add_le _ _).trans (by rw [abs_div, abs_two])
  have hrev_bd : |execRevenueBid fB (bestBid (P γ T ω) (S γ T ω))
      (min (underlyingInventoryProcess q γ t T ω)
        (cumLiquidityBid fB (bestBid (P γ T ω) (S γ T ω))))| ≤
      (|P γ T ω| + |S γ T ω| / 2 + UB) * cumLiquidityBid fB UB := by
    refine (abs_execRevenueBid_le hbook _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add_left hb_bd UB |>.trans_eq (by ring)) hPhiB
  have hcost_bd : |execCostAsk fA (bestAsk (P γ T ω) (S γ T ω))
      (-underlyingInventoryProcess q γ t T ω)| ≤
      (|P γ T ω| + |S γ T ω| / 2 + UA) * |underlyingInventoryProcess q γ t T ω| := by
    rcases le_or_gt 0 (-underlyingInventoryProcess q γ t T ω) with hq0 | hq0
    · have ha_nn : 0 ≤ bestAsk (P γ T ω) (S γ T ω) :=
        (hsys.quotes_nonneg hr.le hρ.le hδ hT_mem ω).2
      have hcost_nn : 0 ≤ execCostAsk fA (bestAsk (P γ T ω) (S γ T ω))
          (-underlyingInventoryProcess q γ t T ω) :=
        execCostAsk_nonneg hbook.integrable ha_nn _
      rw [abs_of_nonneg hcost_nn]
      refine (execCostAsk_le_add_mul_of_nonneg hbook ha_nn hq0).trans ?_
      rw [← abs_neg (underlyingInventoryProcess q γ t T ω), abs_of_nonneg hq0]
      have h1 : bestAsk (P γ T ω) (S γ T ω) + UA ≤ |P γ T ω| + |S γ T ω| / 2 + UA := by
        linarith only [le_abs_self (bestAsk (P γ T ω) (S γ T ω)), ha_bd]
      exact mul_le_mul_of_nonneg_right h1 hq0
    · rw [execCostAsk_apply, invLiquidityAsk_of_nonpos fA hq0.le, Ioc_self, setIntegral_empty,
        abs_zero]
      have hUA_nn := hUA_pos.le
      positivity
  have hpos1 : 0 ≤ (|P γ T ω| + |S γ T ω| / 2 + UB) * cumLiquidityBid fB UB := by
    have := hUB_nn; positivity
  have hpos2 : 0 ≤ (|P γ T ω| + |S γ T ω| / 2 + UA) * |underlyingInventoryProcess q γ t T ω| := by
    have := hUA_pos.le; positivity
  have hpos3 : 0 ≤ Cφ * (|optionInventoryProcess i (Nb γ) (Na γ) t T ω| +
      |optionInventoryProcess i (Nb γ) (Na γ) t T ω| * |P γ T ω|) := by
    have := (isLinearGrowthPayoff_iff.mp hφ).1.le; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (add_nonneg hpos1 hpos2) hpos3), liquidationValue_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · linarith only [hrev_bd, hpos2]
    · rw [abs_neg]; linarith only [hcost_bd, hpos1]
  · rwa [hIT_coe ω]

/-- Derived `μ`-integrability and a.e. pathwise `Ioc t T` integrability of the running quadratic
penalties `g + h` over `[t, T]`. -/
theorem IsControlledMarketSystem.penalty_integrable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : t ∈ Icc 0 T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam Cg Ch : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    let E := marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)
    Integrable (fun ω ↦ ∫ u in Ioc t T,
      g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E u ω)) μ ∧
    (∀ᵐ ω ∂μ, IntegrableOn (fun u ↦
      g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E u ω)) (Ioc t T)) := by
  have hT_mem : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
  have hUA_pos : 0 < UA :=
    (isRightTruncatedOrderBook_iff.mp hsys.state_traj.hbook.rightTruncated).2.1
  rcases (isAdmissibleOptionIntensities_iff.mp hlam) with ⟨hlamB_pos, hlamA_pos, _, _⟩
  rcases optionIntensity_bounds_of_admissible hsys hr hρ hδ hlam hγ with ⟨hrb_le, hra_le⟩
  obtain ⟨_, C2_I, _, _, hInv⟩ := optionInventory_moments (ℱ := ℱ) (μ := μ)
    (ht.1.trans ht.2) hlamB_pos hlamA_pos
  obtain ⟨C2_E, _, hState2⟩ := state_moment_bounds_second (ℱ := ℱ) (μ := μ)
    (ht.1.trans ht.2) (lt_of_lt_of_le hUA_pos (le_max_left _ _)) hHawkes hμM hμP hr hρ hδ
    hsys.state_traj.hη hH1Bar hH2Bar
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨_, _, _, _, _, _, hfinS, _, hfinB, _⟩
  have hQ_meas_slice (u : ℝ) (hu : u ≤ T) : Measurable (underlyingInventoryProcess q γ t u) :=
    (underlyingInventoryProcess_measurable_and_memLp hsys hγ
      (hHM2 T hT_mem).1 (hHP2 T hT_mem).1 hu).1
  have hQ_L2 (u : ℝ) (hu : u ∈ Icc t T) : MemLp (underlyingInventoryProcess q γ t u) 2 μ :=
    (underlyingInventoryProcess_measurable_and_memLp hsys hγ
      (hHM2 T hT_mem).1 (hHP2 T hT_mem).1 hu.2).2
  have hQ_rc : ∀ ω, ∀ u ∈ Ico t T,
      ContinuousWithinAt (fun v ↦ underlyingInventoryProcess q γ t v ω) (Ici u) u := by
    intro ω u _
    have heq : (fun v ↦ underlyingInventoryProcess q γ t v ω) = fun v ↦
        q - stoppingSumFrom γ.sellTimes γ.sellSizes t v ω +
          stoppingSumFrom γ.buyTimes γ.buySizes t v ω :=
      funext fun v ↦ underlyingInventoryProcess_apply q γ t v ω
    rw [heq]
    exact (continuousWithinAt_const.sub (continuousWithinAt_stoppingSumFrom γ.sellSizes
      hfinS t u ω)).add (continuousWithinAt_stoppingSumFrom γ.buySizes hfinB t u ω)
  have hQ_prod : AEStronglyMeasurable (uncurry (underlyingInventoryProcess q γ t))
      ((volume.restrict (Ioc t T)).prod μ) :=
    aestronglyMeasurable_prod_of_rightContinuous ht.2
      (fun u hu ↦ (hQ_meas_slice u hu.2).aestronglyMeasurable) hQ_rc
  have hQ_sq_bd : ∃ K_Q : ℝ, 0 ≤ K_Q ∧
      ∀ u ∈ Ioc t T, ∫ ω, (underlyingInventoryProcess q γ t u ω) ^ 2 ∂μ ≤ K_Q := by
    let Qdom : Ω → ℝ := fun ω ↦ |q| +
      totalLiquidityAsk fA * stoppingCountingProcess γ.buyTimes T ω +
      cumLiquidityBid fB (bestBid e.p e.s) * stoppingCountingProcess γ.sellTimes T ω
    have hQdom_L2 : MemLp Qdom 2 μ :=
      ((memLp_const |q|).add ((hHP2 T hT_mem).1.const_mul (totalLiquidityAsk fA))).add
        ((hHM2 T hT_mem).1.const_mul (cumLiquidityBid fB (bestBid e.p e.s)))
    refine ⟨∫ ω, (Qdom ω) ^ 2 ∂μ, integral_nonneg fun _ ↦ sq_nonneg _, fun u hu ↦ ?_⟩
    refine integral_mono (hQ_L2 u ⟨hu.1.le, hu.2⟩).integrable_sq hQdom_L2.integrable_sq fun ω ↦ ?_
    rw [← sq_abs (underlyingInventoryProcess q γ t u ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (underlyingInventoryProcess_abs_le hsys hγ hu.2 ω) 2
  rcases hQ_sq_bd with ⟨K_Q, _, hKQ_bd⟩
  have hI_int_m : AEStronglyMeasurable
      (uncurry fun u ω ↦ optionInventoryInt i (Nb γ) (Na γ) t u ω)
      ((volume.restrict (Ioc t T)).prod μ) := by
    have hNb_m : AEStronglyMeasurable (uncurry (Nb γ)) ((volume.restrict (Ioc t T)).prod μ) :=
      aestronglyMeasurable_prod_of_rightContinuous ht.2
        (fun u _ ↦
          ((hsys.int_opt_bid.stronglyAdapted_process u).mono (ℱ.le u)).aestronglyMeasurable)
        fun ω u hu ↦
          (continuousWithinAt_seqCountingProcess hsys.orderly_opt_bid u ω).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun v hv ↦
              hsys.count_opt_bid v (ht.1.trans hu.1 |>.trans hv) ω)
            (hsys.count_opt_bid u (ht.1.trans hu.1) ω)
    have hNa_m : AEStronglyMeasurable (uncurry (Na γ)) ((volume.restrict (Ioc t T)).prod μ) :=
      aestronglyMeasurable_prod_of_rightContinuous ht.2
        (fun u _ ↦
          ((hsys.int_opt_ask.stronglyAdapted_process u).mono (ℱ.le u)).aestronglyMeasurable)
        fun ω u hu ↦
          (continuousWithinAt_seqCountingProcess hsys.orderly_opt_ask u ω).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun v hv ↦
              hsys.count_opt_ask v (ht.1.trans hu.1 |>.trans hv) ω)
            (hsys.count_opt_ask u (ht.1.trans hu.1) ω)
    have hNb_t : AEStronglyMeasurable (fun z : ℝ × Ω ↦ Nb γ t z.2)
        ((volume.restrict (Ioc t T)).prod μ) :=
      ((hsys.int_opt_bid.stronglyAdapted_process t).mono (ℱ.le t)).aestronglyMeasurable.comp_snd
    have hNa_t : AEStronglyMeasurable (fun z : ℝ × Ω ↦ Na γ t z.2)
        ((volume.restrict (Ioc t T)).prod μ) :=
      ((hsys.int_opt_ask.stronglyAdapted_process t).mono (ℱ.le t)).aestronglyMeasurable.comp_snd
    have hfl_b := Int.measurable_floor.comp_aemeasurable
      (hNb_m.aemeasurable.sub hNb_t.aemeasurable)
    have hfl_a := Int.measurable_floor.comp_aemeasurable
      (hNa_m.aemeasurable.sub hNa_t.aemeasurable)
    have heq : (uncurry fun u ω ↦ optionInventoryInt i (Nb γ) (Na γ) t u ω) =
        fun z ↦ i + ⌊uncurry (Nb γ) z - Nb γ t z.2⌋ - ⌊uncurry (Na γ) z - Na γ t z.2⌋ := by
      ext ⟨u, ω⟩; simp [optionInventoryInt_apply]
    rw [heq]; exact ((aemeasurable_const.add hfl_b).sub hfl_a).aestronglyMeasurable
  rcases hsys.joint_measurable ht.1 ht.2 hHawkes hμM hμP
    (fun s hs ↦ (hHM1 s hs).1) (fun s hs ↦ (hHP1 s hs).1) with
    ⟨_, _, hPm, hDm, hSm, hlmm, hlpm, _⟩
  let penFn : ℝ → Ω → ℝ := fun u ω ↦
    g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω) +
    h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω)
  have hpen_prod_m : AEStronglyMeasurable (uncurry penFn)
      ((volume.restrict (Ioc t T)).prod μ) := by
    let args : ℝ × Ω → ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ := fun z ↦
      (z.1, uncurry (underlyingInventoryProcess q γ t) z,
        uncurry (fun u ω ↦ optionInventoryInt i (Nb γ) (Na γ) t u ω) z,
        uncurry (P γ) z, uncurry (D γ) z, uncurry (S γ) z,
        uncurry (lamMinus γ) z, uncurry (lamPlus γ) z)
    have hargs_m : AEMeasurable args ((volume.restrict (Ioc t T)).prod μ) :=
      measurable_fst.aemeasurable.prodMk (hQ_prod.aemeasurable.prodMk
        (hI_int_m.aemeasurable.prodMk (hPm.aemeasurable.prodMk (hDm.aemeasurable.prodMk
          (hSm.aemeasurable.prodMk (hlmm.aemeasurable.prodMk hlpm.aemeasurable))))))
    have heq : uncurry penFn = fun z ↦ g z.1 (args z).2.1 (args z).2.2.1
          ⟨(args z).2.2.2.1, (args z).2.2.2.2.1, (args z).2.2.2.2.2.1,
            (args z).2.2.2.2.2.2.1, (args z).2.2.2.2.2.2.2⟩ +
        h z.1 (args z).2.1 (args z).2.2.1 ⟨(args z).2.2.2.1, (args z).2.2.2.2.1,
          (args z).2.2.2.2.2.1, (args z).2.2.2.2.2.2.1, (args z).2.2.2.2.2.2.2⟩ := by
      ext ⟨u, ω⟩; simp [penFn, args, marketStateProcess_apply]
    rw [heq]
    exact ((hsys.g_measurable.comp_aemeasurable hargs_m).aestronglyMeasurable).add
      ((hsys.h_measurable.comp_aemeasurable hargs_m).aestronglyMeasurable)
  have hpen_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ penFn u ω := fun u hu ω ↦
    ((isQuadraticGrowthPenalty_iff.mp (hg.add hh)).2 u ⟨ht.1.trans hu.1.le, hu.2⟩ _ _ _).1
  let K_pen : ℝ := (Cg + Ch) * (1 + K_Q + C2_I * (1 + (i : ℝ) ^ 2) + C2_E * (1 + e.sqNorm))
  have hpen_slice : ∀ u ∈ Ioc t T, Integrable (penFn u) μ ∧ ∫ ω, penFn u ω ∂μ ≤ K_pen := by
    intro u hu
    have hu0T : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    obtain ⟨_, hIu_L2, _, hIu_sq⟩ := hInv i ht.1 hu.1.le hu.2 hsys.int_opt_bid hsys.int_opt_ask
      hsys.orderly_opt_bid hsys.pos_opt_bid hsys.count_opt_bid
      hsys.orderly_opt_ask hsys.pos_opt_ask hsys.count_opt_ask hrb_le hra_le
    obtain ⟨hEu_int, _, _, _, hEu_sq⟩ := hState2 hu0T hsys.state_traj hHM1 hHP1 hHM2 hHP2
    have hIu_sq' : ∫ ω, (optionInventoryProcess i (Nb γ) (Na γ) t u ω) ^ 2 ∂μ ≤
        C2_I * (1 + (i : ℝ) ^ 2) := by simpa only [sq_abs] using hIu_sq
    let domU : Ω → ℝ := fun ω ↦ (Cg + Ch) * (1 + (underlyingInventoryProcess q γ t u ω) ^ 2 +
      (optionInventoryProcess i (Nb γ) (Na γ) t u ω) ^ 2 +
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).sqNorm)
    have hdomU_int : Integrable domU μ :=
      ((((integrable_const 1).add (hQ_L2 u ⟨hu.1.le, hu.2⟩).integrable_sq).add
        hIu_L2.integrable_sq).add hEu_int).const_mul (Cg + Ch)
    have hpen_u_m : AEStronglyMeasurable (penFn u) μ := by
      have hI_u_m : Measurable (fun ω ↦ optionInventoryInt i (Nb γ) (Na γ) t u ω) := by
        have h1 := ((hsys.int_opt_bid.stronglyAdapted_process u).mono (ℱ.le u)).measurable
        have h2 := ((hsys.int_opt_bid.stronglyAdapted_process t).mono (ℱ.le t)).measurable
        have h3 := ((hsys.int_opt_ask.stronglyAdapted_process u).mono (ℱ.le u)).measurable
        have h4 := ((hsys.int_opt_ask.stronglyAdapted_process t).mono (ℱ.le t)).measurable
        have heq : (fun ω ↦ optionInventoryInt i (Nb γ) (Na γ) t u ω) =
            fun ω ↦ i + ⌊Nb γ u ω - Nb γ t ω⌋ - ⌊Na γ u ω - Na γ t ω⌋ :=
          funext fun ω ↦ optionInventoryInt_apply i (Nb γ) (Na γ) t u ω
        rw [heq]
        exact (measurable_const.add (Int.measurable_floor.comp (h1.sub h2))).sub
          (Int.measurable_floor.comp (h3.sub h4))
      have hPm := (hsys.state_traj.pds_measurable u).1
      have hDm := (hsys.state_traj.pds_measurable u).2.1
      have hSm := (hsys.state_traj.pds_measurable u).2.2
      rw [isSubcriticalHawkes_iff] at hHawkes
      have hlm_m := ((hsys.state_traj.lam_integrable hHawkes.1.le hHawkes.2.1 hμM
        hHawkes.2.2.2.1.le hHawkes.2.2.2.2.1 hμP
        (fun s hs ↦ (hHM1 s hs).1) (fun s hs ↦ (hHP1 s hs).1) hu0T).1).aestronglyMeasurable
      have hlp_m := ((hsys.state_traj.lam_integrable hHawkes.1.le hHawkes.2.1 hμM
        hHawkes.2.2.2.1.le hHawkes.2.2.2.2.1 hμP
        (fun s hs ↦ (hHM1 s hs).1) (fun s hs ↦ (hHP1 s hs).1) hu0T).2).aestronglyMeasurable
      let args_u : Ω → ℝ × ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × ℝ := fun ω ↦
        (u, underlyingInventoryProcess q γ t u ω, optionInventoryInt i (Nb γ) (Na γ) t u ω,
          P γ u ω, D γ u ω, S γ u ω, lamMinus γ u ω, lamPlus γ u ω)
      have ha_u : AEMeasurable args_u μ :=
        aemeasurable_const.prodMk ((hQ_meas_slice u hu.2).aemeasurable.prodMk
          (hI_u_m.aemeasurable.prodMk (hPm.aemeasurable.prodMk (hDm.aemeasurable.prodMk
            (hSm.aemeasurable.prodMk (hlm_m.aemeasurable.prodMk hlp_m.aemeasurable))))))
      have heq : penFn u = fun ω ↦ g u (args_u ω).2.1 (args_u ω).2.2.1
            ⟨(args_u ω).2.2.2.1, (args_u ω).2.2.2.2.1, (args_u ω).2.2.2.2.2.1,
              (args_u ω).2.2.2.2.2.2.1, (args_u ω).2.2.2.2.2.2.2⟩ +
          h u (args_u ω).2.1 (args_u ω).2.2.1 ⟨(args_u ω).2.2.2.1, (args_u ω).2.2.2.2.1,
            (args_u ω).2.2.2.2.2.1, (args_u ω).2.2.2.2.2.2.1, (args_u ω).2.2.2.2.2.2.2⟩ := by
        ext ω; simp [penFn, args_u, marketStateProcess_apply]
      rw [heq]
      exact ((hsys.g_measurable.comp_aemeasurable ha_u).aestronglyMeasurable).add
        ((hsys.h_measurable.comp_aemeasurable ha_u).aestronglyMeasurable)
    have hpt_le : ∀ ω, penFn u ω ≤ domU ω := by
      intro ω
      have hgh := ((hg.add hh) |> isQuadraticGrowthPenalty_iff.mp |>.2 u hu0T
        (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω)).2
      have hIc : (optionInventoryInt i (Nb γ) (Na γ) t u ω : ℝ) =
          optionInventoryProcess i (Nb γ) (Na γ) t u ω :=
        optionInventoryInt_coe_eq_of_orderly ht.1 hu.1.le hsys.orderly_opt_bid hsys.count_opt_bid
          hsys.orderly_opt_ask hsys.count_opt_ask i ω
      rw [hIc] at hgh; exact hgh
    have hint_u : Integrable (penFn u) μ := by
      refine hdomU_int.mono hpen_u_m (ae_of_all μ fun ω ↦ ?_)
      have hnn := hpen_nn u hu ω
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hnn, abs_of_nonneg (hnn.trans (hpt_le ω))]
      exact hpt_le ω
    have hEdom : ∫ ω, domU ω ∂μ ≤ K_pen := by
      dsimp only [domU]
      have hq2 := (hQ_L2 u ⟨hu.1.le, hu.2⟩).integrable_sq
      rw [integral_const_mul,
        integral_add
          (f := fun ω ↦ 1 + (underlyingInventoryProcess q γ t u ω) ^ 2 +
            (optionInventoryProcess i (Nb γ) (Na γ) t u ω) ^ 2)
          (g := fun ω ↦
            (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω).sqNorm)
          (((integrable_const 1).add hq2).add hIu_L2.integrable_sq) hEu_int,
        integral_add (f := fun ω ↦ 1 + (underlyingInventoryProcess q γ t u ω) ^ 2)
          (g := fun ω ↦ (optionInventoryProcess i (Nb γ) (Na γ) t u ω) ^ 2)
          ((integrable_const 1).add hq2) hIu_L2.integrable_sq,
        integral_add (f := fun _ ↦ (1 : ℝ))
          (g := fun ω ↦ (underlyingInventoryProcess q γ t u ω) ^ 2) (integrable_const 1) hq2]
      simp only [integral_const, probReal_univ, one_smul]
      have := (isQuadraticGrowthPenalty_iff.mp hg).1
      have := (isQuadraticGrowthPenalty_iff.mp hh).1
      exact mul_le_mul_of_nonneg_left
        (by linarith only [hKQ_bd u hu, hIu_sq', hEu_sq]) (by positivity)
    exact ⟨hint_u, (integral_mono hint_u hdomU_int hpt_le).trans hEdom⟩
  obtain ⟨hint_pen, hae_pen, _⟩ :=
    integrable_and_expectation_time_integral_le ht.2 hpen_prod_m hpen_nn hpen_slice
  exact ⟨hint_pen, hae_pen⟩

private lemma controlled_payoff_components_integrable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : t ∈ Icc 0 T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam Cφ Cg Ch : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ) (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch) (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    Integrable (underlyingImpulseCash fB fA c (P γ) (S γ) γ t T) μ ∧
    Integrable (fun ω ↦ liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω)) μ ∧
    Integrable (fun ω ↦ ∫ u in Ioc t T,
      g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ) u ω)) μ :=
  ⟨hsys.underlyingImpulseCash_integrable ht hHawkes hμM hμP hr hρ hδ hγ hH1Bar hH2Bar
      hHM1 hHP1 hHM2 hHP2,
    hsys.liquidation_integrable ht hHawkes hμM hμP hr hρ hδ hlam hφ hγ hH1Bar hH2Bar
      hHM1 hHP1 hHM2 hHP2,
    (hsys.penalty_integrable ht hHawkes hμM hμP hr hρ hδ hlam hg hh hγ hH1Bar hH2Bar
      hHM1 hHP1 hHM2 hHP2).1⟩

/-- Derived `μ`-integrability of `reducedPathPayoff` under uniform intervention-moment bounds
`H1Bar, H2Bar ≥ 0` and option-flow integrability `IsOptionFlowIntegrable`. -/
theorem IsControlledMarketSystem.payoff_integrable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (ht : t ∈ Icc 0 T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam Cφ Cg Ch : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ) (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch) (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    (hopt : IsOptionFlowIntegrable μ lamB lamA
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    Integrable (fun ω ↦ reducedPathPayoff fB fA φ lamB lamA g h c q i
      (P γ) (S γ) (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ))
      (Nb γ) (Na γ) γ t T ω) μ := by
  let E := marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)
  rcases hopt with ⟨hPathB, hPathA, hIntB, hIntA⟩
  have hFlow_int : Integrable (fun ω ↦ ∫ u in Ioc t T,
      (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω) -
        γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω))) μ := by
    have hcongr : (fun ω ↦ ∫ u in Ioc t T,
        (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω) -
          γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω))) =ᵐ[μ]
        (fun ω ↦ (∫ u in Ioc t T,
          γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω)) -
          ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) := by
      filter_upwards [hPathA, hPathB] with ω hA hB
      exact integral_sub hA hB
    exact (hIntA.sub hIntB).congr hcongr.symm
  obtain ⟨hImp, hLiq, hPen⟩ := controlled_payoff_components_integrable hsys ht hHawkes hμM hμP
    hr hρ hδ hlam hφ hg hh hγ hH1Bar hH2Bar hHM1 hHP1 hHM2 hHP2
  have heq : (fun ω ↦ reducedPathPayoff fB fA φ lamB lamA g h c q i (P γ) (S γ) E
      (Nb γ) (Na γ) γ t T ω) =
      ((fun ω ↦ ∫ u in Ioc t T, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω) -
        γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω))) +
        underlyingImpulseCash fB fA c (P γ) (S γ) γ t T +
        fun ω ↦ liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
          (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω)) -
        fun ω ↦ ∫ u in Ioc t T,
          g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
            (E u ω) +
          h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
            (E u ω) := by
    ext ω; simp [reducedPathPayoff_apply]
  rw [heq]; exact ((hFlow_int.add hImp).add hLiq).sub hPen

/-- Derived Proposition 2.1 identity `controlledObjective ... = x + reducedObjective ...` directly
from `IsControlledMarketSystem`, `IsAdmissibleStrategy`, and `IsOptionFlowIntegrable` (with no
`hEq` or `simplePredictable` callbacks). -/
theorem IsControlledMarketSystem.controlledObjective_eq_add_reducedObjective
    [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (x : ℝ) (ht : t ∈ Icc 0 T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam Cφ Cg Ch : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ) (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch) (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    (hopt : IsOptionFlowIntegrable μ lamB lamA
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    controlledObjective μ fB fA φ g h x c q i τb τa P S
      (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
      Nb Na γ t T =
      x + reducedObjective μ fB fA φ lamB lamA g h c q i P S
        (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
        Nb Na γ t T := by
  rcases hopt with ⟨hPathB, hPathA, hIntB, hIntA⟩
  rcases hsys.optIntensity_prod_measurable ht.1 ht.2 hHawkes hμM hμP hγ
    (fun s hs ↦ (hHM1 s hs).1) (fun s hs ↦ (hHP1 s hs).1) with ⟨hrmB, hrmA⟩
  obtain ⟨hImp, hLiq, hPen⟩ := controlled_payoff_components_integrable hsys ht hHawkes hμM hμP
    hr hρ hδ hlam hφ hg hh hγ hH1Bar hH2Bar hHM1 hHP1 hHM2 hHP2
  exact Papers.arxiv_2511_02518.controlledObjective_eq_add_reducedObjective μ fB fA φ lamB lamA
    g h x c q i τb τa P S
    (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ')) Nb Na γ
    ht.1 ht.2 hγ hsys.int_opt_bid hsys.int_opt_ask hsys.orderly_opt_bid hsys.orderly_opt_ask
    hsys.count_opt_bid hsys.count_opt_ask hrmB hrmA hPathB hPathA hIntB hIntA hImp hLiq hPen

/-- Derived `μ`-integrability of `controlledPathPayoff` directly from `IsControlledMarketSystem`,
`IsAdmissibleStrategy`, and `IsOptionFlowIntegrable`. -/
theorem IsControlledMarketSystem.controlledPayoff_integrable [IsProbabilityMeasure μ]
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ)
    (x : ℝ) (ht : t ∈ Icc 0 T)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    {lamBBar lamABar Clam Cφ Cg Ch : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ) (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch) (hγ : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ)
    (hopt : IsOptionFlowIntegrable μ lamB lamA
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T)
    {H1Bar H2Bar : ℝ} (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar)
    (hHM1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar)
    (hHP1 : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar)
    (hHM2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar)
    (hHP2 : ∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) :
    Integrable (fun ω ↦ controlledPathPayoff fB fA φ g h x c q i (τb γ) (τa γ)
      (P γ) (S γ) (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ))
      (Nb γ) (Na γ) γ t T ω) μ := by
  let E := marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)
  rcases hopt with ⟨hPathB, hPathA, hIntB, hIntA⟩
  rcases hsys.optIntensity_prod_measurable ht.1 ht.2 hHawkes hμM hμP hγ
    (fun s hs ↦ (hHM1 s hs).1) (fun s hs ↦ (hHP1 s hs).1) with ⟨hrmB, hrmA⟩
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨hα_pred, hβ_pred, _⟩
  obtain ⟨hCA_int, _⟩ := integral_processCountingIntegral_eq_setIntegral_Ioc ht.1 ht.2
    hsys.int_opt_ask hsys.orderly_opt_ask hsys.count_opt_ask hrmA hα_pred
    (fun u hu ω ↦ (hγ.quotes_nonneg (ht.1.trans hu.1.le) ω).2) hPathA hIntA
  obtain ⟨hCB_int, _⟩ := integral_processCountingIntegral_eq_setIntegral_Ioc ht.1 ht.2
    hsys.int_opt_bid hsys.orderly_opt_bid hsys.count_opt_bid hrmB hβ_pred
    (fun u hu ω ↦ (hγ.quotes_nonneg (ht.1.trans hu.1.le) ω).1) hPathB hIntB
  have hOpt_int : Integrable (optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T) μ :=
    (show optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T =
      processCountingIntegral γ.alpha (τa γ) t T -
        processCountingIntegral γ.beta (τb γ) t T from optionCashFlow_def _ _ _ _ _ _) ▸
      hCA_int.sub hCB_int
  obtain ⟨hImp, hLiq, hPen⟩ := controlled_payoff_components_integrable hsys ht hHawkes hμM hμP
    hr hρ hδ hlam hφ hg hh hγ hH1Bar hH2Bar hHM1 hHP1 hHM2 hHP2
  have hcash : Integrable (cashProcess fB fA x c (τb γ) (τa γ) (P γ) (S γ) γ t T) μ := by
    have heq : cashProcess fB fA x c (τb γ) (τa γ) (P γ) (S γ) γ t T =
        (fun _ ↦ x) + optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T +
          underlyingImpulseCash fB fA c (P γ) (S γ) γ t T := by
      ext ω; simp [cashProcess_apply]
    rw [heq]; exact ((integrable_const x).add hOpt_int).add hImp
  have heq : (fun ω ↦ controlledPathPayoff fB fA φ g h x c q i (τb γ) (τa γ)
      (P γ) (S γ) E (Nb γ) (Na γ) γ t T ω) =
      (cashProcess fB fA x c (τb γ) (τa γ) (P γ) (S γ) γ t T +
        fun ω ↦ liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
          (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω)) -
        fun ω ↦ ∫ u in Ioc t T,
          g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
            (E u ω) +
          h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
            (E u ω) := by
    ext ω; simp [controlledPathPayoff_apply]
  rw [heq]; exact (hcash.add hLiq).sub hPen

end ControlledPayoffIntegrability

end Papers.arxiv_2511_02518
