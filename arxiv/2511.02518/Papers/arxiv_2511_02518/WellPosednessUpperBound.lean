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

public import Papers.arxiv_2511_02518.WellPosedness

/-!
# Repaired Value-Function Upper Bound and Well-Posedness (Prop. A.3 & Theorem 3.1)

Formalization of the repaired Proposition A.3
(`\label{PROP:market_making_upper_bound_value_function}`, `main.tex` lines 1839–1919) and
Theorem 3.1 (`\label{TH:market_making_well_posedness_single}`, `main.tex` lines 754–764) on the
controlled bounded-moment admissible set `controlledBoundedAdmissibleSet` (combining uniform
intervention moments `(H1Bar, H2Bar)`, dynamic pre-trade bid admissibility, option-flow
integrability, and the non-oracle coupled system `IsControlledMarketSystem`), propagating bounds
to both `reducedValueFun` (`v`) and `fullValueFun` (`ṽ = x + v`) across the full admissible
domain `-totalLiquidityAsk fA < q`, from Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath,
*Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §3.3 & Appendix A.2).

## Main declarations

- **Bounded-moment & controlled admissible sets**:
  `boundedMomentAdmissibleSet`, `mem_boundedMomentAdmissibleSet_iff`,
  `passiveNoImpulseStrategy_mem_boundedMomentAdmissibleSet`,
  `controlledBoundedAdmissibleSet`, `mem_controlledBoundedAdmissibleSet_iff`.
- **Repaired Proposition A.3 & Theorem 3.1 (`main.tex` lines 754–764 & 1839–1919)**:
  `reducedObjective_upper_bound_of_intervention_moments`,
  `reducedValueFun_bddAbove_and_upper_bound`, `valueFunction_wellPosed_bounds`.

## Source correspondence

- `\label{PROP:market_making_upper_bound_value_function}` (`main.tex` lines 1839–1919):
  `reducedObjective_upper_bound_of_intervention_moments`,
  `reducedValueFun_bddAbove_and_upper_bound`.
- `\label{TH:market_making_well_posedness_single}` (`main.tex` lines 754–764):
  `valueFunction_wellPosed_bounds`.

## Formalization notes

1. **Proposition A.3 & Theorem 3.1 (`\label{PROP:market_making_upper_bound_value_function}`,
   `\label{TH:market_making_well_posedness_single}`, `main.tex` lines 754–764 & 1839–1919)**:
   Definition 2.2 (`\label{DEF:admissible_strategies}`, line 412) requires per-strategy moment
   finiteness `𝔼[H_T^±] < ∞` and `𝔼[(H_T^±)²] < ∞` without a uniform cap across `γ ∈ 𝒜`. On the
   canonical unit-rate Poisson space (`PumpBuyCounterexample.lean` &
   `WellPosednessCounterexample.lean`), when `c = 0`, `η = 1`, `i = 1`, and `f_A` vanishes near
   `0`, an admissible sequence drives `reducedObjective` to `+∞`. Restricting to
   `controlledBoundedAdmissibleSet` restores Proposition A.3 and Theorem 3.1 across
   `-totalLiquidityAsk fA < q` (see `README.md#formalization-notes` Items 3 & 5).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### Repaired Proposition A.3 and Theorem 3.1: Upper Bound and Well-Posedness -/

section ValueFunctionUpperBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h12 := sq_add_two_le (a + b) (c + d)
  have h1 := sq_add_two_le a b
  have h2 := sq_add_two_le c d
  linarith only [h12, h1, h2]

/-- Admissible strategy class `𝒜_{H̄₁, H̄₂}(p, s, q)` equipped with uniform first- and second-moment
bounds `𝔼[H_T^±] ≤ H1Bar` and `𝔼[(H_T^±)²] ≤ H2Bar` on `[0, T]` (`main.tex` Def. 2.2 & Prop. A.3
repaired). -/
def boundedMomentAdmissibleSet (ℱ : Filtration ℝ mΩ) (μ : Measure Ω)
    (fB fA : ℝ → ℝ) (T p s q H1Bar H2Bar : ℝ) : Set (OptionUnderlyingStrategy Ω) :=
  {γ | IsAdmissibleStrategy ℱ μ fB fA T p s q γ ∧
    ∫ ω, stoppingCountingProcess γ.sellTimes T ω ∂μ ≤ H1Bar ∧
    ∫ ω, stoppingCountingProcess γ.buyTimes T ω ∂μ ≤ H1Bar ∧
    ∫ ω, (stoppingCountingProcess γ.sellTimes T ω) ^ 2 ∂μ ≤ H2Bar ∧
    ∫ ω, (stoppingCountingProcess γ.buyTimes T ω) ^ 2 ∂μ ≤ H2Bar}

omit [IsProbabilityMeasure μ] in
/-- Membership characterization for `boundedMomentAdmissibleSet`. -/
@[grind =]
theorem mem_boundedMomentAdmissibleSet_iff {fB fA : ℝ → ℝ} {T p s q H1Bar H2Bar : ℝ}
    {γ : OptionUnderlyingStrategy Ω} :
    γ ∈ boundedMomentAdmissibleSet ℱ μ fB fA T p s q H1Bar H2Bar ↔
      IsAdmissibleStrategy ℱ μ fB fA T p s q γ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes T ω ∂μ ≤ H1Bar ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes T ω ∂μ ≤ H1Bar ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes T ω) ^ 2 ∂μ ≤ H2Bar ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes T ω) ^ 2 ∂μ ≤ H2Bar := by
  rfl

omit [IsProbabilityMeasure μ] in
/-- `passiveNoImpulseStrategy Ω α0` belongs to `boundedMomentAdmissibleSet` for any `0 ≤ H1Bar`
and `0 ≤ H2Bar`. -/
theorem passiveNoImpulseStrategy_mem_boundedMomentAdmissibleSet
    {fB fA : ℝ → ℝ} {T p s q α0 H1Bar H2Bar : ℝ}
    (hα0 : 0 ≤ α0) (hcumB : 0 ≤ cumLiquidityBid fB (bestBid p s))
    (hq_gt : -totalLiquidityAsk fA < q) (htotA : 0 ≤ totalLiquidityAsk fA)
    (hH1 : 0 ≤ H1Bar) (hH2 : 0 ≤ H2Bar) :
    passiveNoImpulseStrategy Ω α0 ∈
      boundedMomentAdmissibleSet ℱ μ fB fA T p s q H1Bar H2Bar := by
  rw [mem_boundedMomentAdmissibleSet_iff]
  have hS0 : (fun ω : Ω ↦ stoppingCountingProcess (passiveNoImpulseStrategy Ω α0).sellTimes T ω) =
      0 := funext fun ω ↦ by simp
  have hB0 : (fun ω : Ω ↦ stoppingCountingProcess (passiveNoImpulseStrategy Ω α0).buyTimes T ω) =
      0 := funext fun ω ↦ by simp
  have hS2 : (fun ω : Ω ↦
      (stoppingCountingProcess (passiveNoImpulseStrategy Ω α0).sellTimes T ω) ^ 2) = 0 :=
    funext fun ω ↦ by simp
  have hB2 : (fun ω : Ω ↦
      (stoppingCountingProcess (passiveNoImpulseStrategy Ω α0).buyTimes T ω) ^ 2) = 0 :=
    funext fun ω ↦ by simp
  refine ⟨isAdmissibleStrategy_passiveNoImpulseStrategy ℱ μ hα0 hcumB hq_gt htotA, ?_, ?_, ?_, ?_⟩
  · rw [hS0, Pi.zero_def, integral_zero]; exact hH1
  · rw [hB0, Pi.zero_def, integral_zero]; exact hH1
  · rw [hS2, Pi.zero_def, integral_zero]; exact hH2
  · rw [hB2, Pi.zero_def, integral_zero]; exact hH2

/-- Controlled bounded-moment admissible optimization set `𝒜^{ctrl}_{H̄₁, H̄₂}` intersecting
`boundedMomentAdmissibleSet` with dynamic bid-size admissibility, option-flow integrability, and
`IsControlledMarketSystem`. -/
def controlledBoundedAdmissibleSet (ℱ : Filtration ℝ mΩ) (μ : Measure Ω)
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q : ℝ) (i : ℤ)
    (e : MarketState) (H1Bar H2Bar : ℝ)
    (P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ) :
    Set (OptionUnderlyingStrategy Ω) :=
  {γ | γ ∈ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar ∧
    IsDynamicallyAdmissibleBidSizes fB (P γ) (S γ) γ t T ∧
    IsOptionFlowIntegrable μ lamB lamA
      (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T ∧
    IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ}

omit [IsProbabilityMeasure μ] in
/-- Membership characterization for `controlledBoundedAdmissibleSet`. -/
@[grind =]
theorem mem_controlledBoundedAdmissibleSet_iff
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q : ℝ} {i : ℤ}
    {e : MarketState} {H1Bar H2Bar : ℝ}
    {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ}
    {γ : OptionUnderlyingStrategy Ω} :
    γ ∈ controlledBoundedAdmissibleSet ℱ μ fB fA φ lamB lamA g h
        θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e H1Bar H2Bar
        P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa ↔
      γ ∈ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar ∧
      IsDynamicallyAdmissibleBidSizes fB (P γ) (S γ) γ t T ∧
      IsOptionFlowIntegrable μ lamB lamA
        (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T ∧
      IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
        θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
        P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ := by
  rfl

omit [IsProbabilityMeasure μ] in
private lemma sub_time_moments_of_admissible {fB fA : ℝ → ℝ} {T p s q H1Bar H2Bar : ℝ}
    {γ : OptionUnderlyingStrategy Ω}
    (hγ : γ ∈ boundedMomentAdmissibleSet ℱ μ fB fA T p s q H1Bar H2Bar) :
    (∀ u ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes u) μ ∧
      ∫ ω, stoppingCountingProcess γ.sellTimes u ω ∂μ ≤ H1Bar) ∧
    (∀ u ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes u) μ ∧
      ∫ ω, stoppingCountingProcess γ.buyTimes u ω ∂μ ≤ H1Bar) ∧
    (∀ u ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes u) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.sellTimes u ω) ^ 2 ∂μ ≤ H2Bar) ∧
    (∀ u ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes u) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ.buyTimes u ω) ^ 2 ∂μ ≤ H2Bar) := by
  rw [mem_boundedMomentAdmissibleSet_iff] at hγ
  rcases hγ with ⟨hadm, hS1, hB1, hS2, hB2⟩
  rw [isAdmissibleStrategy_iff] at hadm
  rcases hadm with ⟨_, _, _, hstS, hstB, _, hfinS, _, hfinB, _, _, hintS, hL2S, hintB, hL2B⟩
  have hmeas_count (τ : ℕ → Ω → WithTop ℝ) (hst : ∀ k, IsStoppingTime ℱ (τ k))
      (hfin : ∀ (v : ℝ) ω, ∃ M : ℕ, ∀ k ≥ M, (v : WithTop ℝ) < τ k ω) (u : ℝ) :
      AEStronglyMeasurable (stoppingCountingProcess τ u) μ := by
    refine Measurable.aestronglyMeasurable <| measurable_of_tendsto_metrizable'
      (f := fun M ω ↦ ∑ k ∈ Finset.range M, if τ k ω ≤ (u : WithTop ℝ) then (1 : ℝ) else 0)
      atTop (fun M ↦ Finset.measurable_sum _ fun k _ ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    · have hm : MeasurableSet[mΩ] {ω | τ k ω ≤ (u : WithTop ℝ)} := ℱ.le u _ (hst k u)
      exact Measurable.ite hm measurable_const measurable_const
    · obtain ⟨M, hM⟩ := hfin u ω
      exact tendsto_atTop_of_eventually_const (i₀ := M) fun K hK ↦
        (stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦ hM k (hK.trans hk)).symm
  have hmono_helper (τ : ℕ → Ω → WithTop ℝ) (hst : ∀ k, IsStoppingTime ℱ (τ k))
      (hfin : ∀ (v : ℝ) ω, ∃ M : ℕ, ∀ k ≥ M, (v : WithTop ℝ) < τ k ω)
      (hintT : Integrable (stoppingCountingProcess τ T) μ)
      (hL2T : MemLp (stoppingCountingProcess τ T) 2 μ)
      (hE1 : ∫ ω, stoppingCountingProcess τ T ω ∂μ ≤ H1Bar)
      (hE2 : ∫ ω, (stoppingCountingProcess τ T ω) ^ 2 ∂μ ≤ H2Bar) :
      (∀ u ∈ Icc 0 T, Integrable (stoppingCountingProcess τ u) μ ∧
        ∫ ω, stoppingCountingProcess τ u ω ∂μ ≤ H1Bar) ∧
      (∀ u ∈ Icc 0 T, MemLp (stoppingCountingProcess τ u) 2 μ ∧
        ∫ ω, (stoppingCountingProcess τ u ω) ^ 2 ∂μ ≤ H2Bar) := by
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hle : ∀ ω, stoppingCountingProcess τ u ω ≤ stoppingCountingProcess τ T ω :=
        fun ω ↦ stoppingCountingProcess_mono_time hfin ω hu.2
      have hint_u : Integrable (stoppingCountingProcess τ u) μ := by
        refine hintT.mono (hmeas_count τ hst hfin u) (ae_of_all μ fun ω ↦ ?_)
        have hnn := stoppingCountingProcess_nonneg τ u ω
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
          abs_of_nonneg (hnn.trans (hle ω))]
        exact hle ω
      exact ⟨hint_u, (integral_mono hint_u hintT hle).trans hE1⟩
    · have hle : ∀ ω, stoppingCountingProcess τ u ω ≤ stoppingCountingProcess τ T ω :=
        fun ω ↦ stoppingCountingProcess_mono_time hfin ω hu.2
      have hL2_u : MemLp (stoppingCountingProcess τ u) 2 μ := by
        refine hL2T.mono (hmeas_count τ hst hfin u) (ae_of_all μ fun ω ↦ ?_)
        have hnn := stoppingCountingProcess_nonneg τ u ω
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
          abs_of_nonneg (hnn.trans (hle ω))]
        exact hle ω
      have hsq_le : ∀ ω, (stoppingCountingProcess τ u ω) ^ 2 ≤
          (stoppingCountingProcess τ T ω) ^ 2 :=
        fun ω ↦ pow_le_pow_left₀ (stoppingCountingProcess_nonneg τ u ω) (hle ω) 2
      exact ⟨hL2_u, (integral_mono hL2_u.integrable_sq hL2T.integrable_sq hsq_le).trans hE2⟩
  obtain ⟨hSm1, hSm2⟩ := hmono_helper γ.sellTimes (fun k ↦ (hstS k).choose) hfinS hintS hL2S hS1 hS2
  obtain ⟨hBm1, hBm2⟩ := hmono_helper γ.buyTimes (fun k ↦ (hstB k).choose) hfinB hintB hL2B hB1 hB2
  exact ⟨hSm1, hBm1, hSm2, hBm2⟩

/-- **Repaired Proposition A.3 (Strategy-level quadratic upper bound)**
(`\label{PROP:market_making_upper_bound_value_function}`, `main.tex` lines 1839–1919):
Under Assumptions 2.1–2.6 with `0 ≤ c` and uniform intervention-moment bounds `H1Bar, H2Bar ≥ 0`,
there exists a constant `C_plus > 0` depending only on `T`, the model parameters, and
`(H1Bar, H2Bar)` such that every `γ ∈ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar`
satisfying `IsDynamicallyAdmissibleBidSizes`, `IsOptionFlowIntegrable`, and
`IsControlledMarketSystem` obeys `reducedObjective ... γ t T ≤ C_plus * (1 + i² + e.sqNorm)`. -/
theorem reducedObjective_upper_bound_of_intervention_moments
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c T Cb lamBBar lamABar Clam
      Cφ Cg Ch H1Bar H2Bar : ℝ}
    (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (hb : IsLinearGrowthRefPrice b T Cb)
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ)
    (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch)
    (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar) :
    ∃ C_plus : ℝ, 0 < C_plus ∧
      ∀ {t q : ℝ} {i : ℤ} {e : MarketState} {γ : OptionUnderlyingStrategy Ω}
        {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ},
        t ∈ Icc 0 T →
        γ ∈ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar →
        IsDynamicallyAdmissibleBidSizes fB (P γ) (S γ) γ t T →
        IsOptionFlowIntegrable μ lamB lamA
          (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T →
        IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ →
        reducedObjective μ fB fA φ lamB lamA g h c q i P S
          (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
          Nb Na γ t T ≤ C_plus * (1 + (i : ℝ) ^ 2 + e.sqNorm) := by
  have hUA_pos : 0 < UA := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).2.1
  let Ustar := max UA UB
  have hUstar : 0 < Ustar := lt_of_lt_of_le hUA_pos (le_max_left _ _)
  rcases (isAdmissibleOptionIntensities_iff.mp hlam) with
    ⟨hlamB_pos, hlamA_pos, hClam_pos, hlam_pt⟩
  have hCb_pos := (isLinearGrowthRefPrice_iff.mp hb).1
  have hCφ_pos := (isLinearGrowthPayoff_iff.mp hφ).1
  obtain ⟨_, C2_I, _, hC2I_pos, hInv⟩ := optionInventory_moments (ℱ := ℱ) (μ := μ)
    hT hlamB_pos hlamA_pos
  obtain ⟨C1_E, hC1E_pos, hState1⟩ := state_moment_bounds_first (ℱ := ℱ) (μ := μ)
    hT hUstar hHawkes hμM hμP hr hρ hδ hη hH1Bar
  obtain ⟨C2_E, hC2E_pos, hState2⟩ := state_moment_bounds_second (ℱ := ℱ) (μ := μ)
    hT hUstar hHawkes hμM hμP hr hρ hδ hη hH1Bar hH2Bar
  have hHawkes' := hHawkes
  rw [isSubcriticalHawkes_iff] at hHawkes'
  rcases hHawkes' with ⟨hthM, hkapM, hsubM, hthP, hkapP, hsubP⟩
  obtain ⟨_, C2_tHM, _, hC2_tHM, hM2⟩ := hawkes_moments_with_intervention_second (ℱ := ℱ) (μ := μ)
    hT hthM hμM hkapM hsubM hH1Bar hH2Bar
  obtain ⟨_, C2_tHP, _, hC2_tHP, hP2⟩ := hawkes_moments_with_intervention_second (ℱ := ℱ) (μ := μ)
    hT hthP hμP hkapP hsubP hH1Bar hH2Bar
  let C_rate := Clam + (lamABar + lamBBar) * Cb
  have hCrate_pos : 0 < C_rate := by dsimp only [C_rate]; positivity
  let C_flow := 4 * T * C_rate * (1 + C1_E)
  let PhiB := cumLiquidityBid fB UB
  have hPhiB_nn : 0 ≤ PhiB := cumLiquidityBid_nonneg hbook.integrable UB
  let C_liq := PhiB * (1 / 2 + (1 / 2) * C2_E) + Cφ * (1 / 2 + C2_I + (1 / 2) * C2_E)
  let C_sell := PhiB * (8 + 2 * Ustar ^ 2 * (C2_tHP + C2_tHM + 2 * H2Bar) + (1 / 2) * H2Bar)
  let C_plus := 1 + C_flow + C_liq + C_sell
  have hCp_pos : 0 < C_plus := by
    dsimp only [C_plus, C_flow, C_liq, C_sell]; positivity
  refine ⟨C_plus, hCp_pos, ?_⟩
  intro t q i e γ P D S lamMinus lamPlus NMinus NPlus Nb Na
    τMinus τPlus markMinus markPlus τb τa ht hγ hdyn hopt hsys
  let E := marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨hHM1, hHP1, hHM2, hHP2⟩ := sub_time_moments_of_admissible hγ
  have hadm := (mem_boundedMomentAdmissibleSet_iff.mp hγ).1
  rcases (isAdmissibleStrategy_iff.mp hadm) with
    ⟨_, _, _, _, _, _, hfinS, _, hfinB, _, _, _, _, _, _⟩
  have hrb_le : ∀ s ∈ Icc 0 T, ∀ ω,
      lamB s (γ.alpha s ω) (γ.beta s ω) (E s ω) ≤ lamBBar := fun s hs ω ↦ by
    rcases hadm.quotes_nonneg hs.1 ω with ⟨hβ, hα⟩
    exact (hlam_pt s hs _ hα _ hβ (E s ω) (hsys.state_domainValid hr hρ hδ hs ω)).2.1
  have hra_le : ∀ s ∈ Icc 0 T, ∀ ω,
      lamA s (γ.alpha s ω) (γ.beta s ω) (E s ω) ≤ lamABar := fun s hs ω ↦ by
    rcases hadm.quotes_nonneg hs.1 ω with ⟨hβ, hα⟩
    exact (hlam_pt s hs _ hα _ hβ (E s ω) (hsys.state_domainValid hr hρ hδ hs ω)).2.2.2.1
  let R_norm : ℝ := 1 + (i : ℝ) ^ 2 + e.sqNorm
  have hR_nn : 0 ≤ R_norm := by
    have := e.sqNorm_nonneg; dsimp only [R_norm]; positivity
  -- 1. Order-flow drift bound on [t, T]
  let domFlow : ℝ → Ω → ℝ := fun u ω ↦ C_rate * (1 + (E u ω).l1Norm)
  have hdomFlow_meas : AEStronglyMeasurable (uncurry domFlow)
      ((volume.restrict (Ioc t T)).prod μ) := by
    have hE1 := (hsys.joint_measurable ht.1 ht.2 hHawkes hμM hμP
      (fun s hs ↦ (hHM1 s hs).1) (fun s hs ↦ (hHP1 s hs).1)).1
    exact (aestronglyMeasurable_const.add hE1).const_mul C_rate
  have hdomFlow_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ domFlow u ω := fun u _ ω ↦ by
    dsimp only [domFlow]
    have := (E u ω).l1Norm_nonneg; positivity
  let K_flow : ℝ := C_rate * ((1 + C1_E) * (1 + e.l1Norm))
  have hKflow_nn : 0 ≤ K_flow := by
    have := e.l1Norm_nonneg; dsimp only [K_flow]; positivity
  have hdomFlow_slice : ∀ u ∈ Ioc t T, Integrable (domFlow u) μ ∧
      ∫ ω, domFlow u ω ∂μ ≤ K_flow := by
    intro u hu
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    obtain ⟨hEu_l1_int, hEu_l1⟩ := hState1 hu_mem hsys.state_traj hHM1 hHP1
    have hint_u : Integrable (domFlow u) μ :=
      ((integrable_const 1).add hEu_l1_int).const_mul C_rate
    have hint_val : ∫ ω, domFlow u ω ∂μ ≤ K_flow := by
      dsimp only [domFlow]
      rw [integral_const_mul, integral_add (integrable_const 1) hEu_l1_int]
      simp only [integral_const, probReal_univ, one_smul]
      refine mul_le_mul_of_nonneg_left ?_ hCrate_pos.le
      have hl1_nn := e.l1Norm_nonneg
      linarith only [hEu_l1, hl1_nn]
    exact ⟨hint_u, hint_val⟩
  obtain ⟨hdomFlow_int, hdomFlow_ae_on, hdomFlow_E⟩ :=
    integrable_and_expectation_time_integral_le ht.2 hdomFlow_meas hdomFlow_nn
      hdomFlow_slice
  have hPathA_on := hopt.2.1
  have hPathB_on := hopt.1
  have hflow_ae : ∀ᵐ ω ∂μ, ∫ u in Ioc t T,
      (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω) -
        γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω)) ≤
      ∫ u in Ioc t T, domFlow u ω := by
    filter_upwards [hdomFlow_ae_on, hPathA_on, hPathB_on] with ω hdom_on hA_on hB_on
    refine setIntegral_mono_on (hA_on.sub hB_on) hdom_on measurableSet_Ioc fun u hu ↦ ?_
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    rcases hadm.quotes_nonneg hu_mem.1 ω with ⟨hβ, hα⟩
    exact optionOrderFlowRate_le hb hlam hu_mem hα hβ (hsys.state_domainValid hr hρ hδ hu_mem ω)
  have hflow_E_le : ∫ ω, (∫ u in Ioc t T, domFlow u ω) ∂μ ≤ C_flow * R_norm := by
    have hT_sub : (T - t) * K_flow ≤ T * K_flow :=
      mul_le_mul_of_nonneg_right (by linarith only [ht.1]) hKflow_nn
    have hl1_4 := e.one_add_l1Norm_le_four_mul_one_add_sqNorm
    have h4_le : 1 + e.l1Norm ≤ 4 * R_norm := by
      dsimp only [R_norm]; linarith only [hl1_4, sq_nonneg (i : ℝ)]
    have hK_le : T * K_flow ≤ C_flow * R_norm := by
      dsimp only [K_flow, C_flow]
      have hc0 : 0 ≤ T * C_rate * (1 + C1_E) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h4_le hc0
      linarith only [hmul]
    linarith only [hdomFlow_E, hT_sub, hK_le]
  -- 2. Running penalties are non-negative so -∫(g + h) ≤ 0
  have hpen_nn : ∀ ω, 0 ≤ ∫ u in Ioc t T,
      (g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E u ω) +
       h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E u ω)) := by
    intro ω
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    exact ((hg.add hh) |> isQuadraticGrowthPenalty_iff.mp |>.2 u hu_mem _ _ _).1
  -- 3. Buy impulses are non-positive (pre-jump ask quotes ≥ 0)
  have hbuy_nonpos : ∀ ω, stoppingSumFrom γ.buyTimes
      (fun j ω' ↦ -execCostAsk fA (preJumpBestAsk (P γ) (S γ) (γ.buyTimes j ω').untopA ω')
        (γ.buySizes j ω') - c) t T ω ≤ 0 := by
    intro ω
    refine stoppingSumFrom_nonpos_of_le_zero hfinB t T fun j hge hle ↦ ?_
    have hne : γ.buyTimes j ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    have hu_pos : 0 < (γ.buyTimes j ω).untopA := by
      cases hτ : γ.buyTimes j ω with
      | top => exact absurd hτ hne
      | coe u =>
        have hpos_wt := hsys.state_traj.strat_pos.2 j ω
        rw [hτ, WithTop.coe_pos] at hpos_wt
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        exact hpos_wt
    have hu_le : (γ.buyTimes j ω).untopA ≤ T := by
      cases hτ : γ.buyTimes j ω with
      | top => exact absurd hτ hne
      | coe u =>
        have hle_wt := hle
        rw [hτ, WithTop.coe_le_coe] at hle_wt
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        exact hle_wt
    have ha_nn := (hsys.preJump_quotes_nonneg hr.le hρ.le hδ hu_pos hu_le ω).2
    have hcost_nn := execCostAsk_nonneg hbook.integrable ha_nn (γ.buySizes j ω)
    linarith only [hcost_nn, hc]
  -- 4. Sell impulses bound: ∑_{ν_k ∈ [t, T]} (P_B(preJumpBestBid, ξ_k^-) - c) ≤ PhiB * Pbar * H_T^-
  have he_dom := MarketState.isDomainValid_iff.mp hsys.state_traj.init_valid
  rcases he_dom with ⟨_, _, hlm0, hlp0⟩
  have hlam_i : ∀ s ∈ Icc 0 T, Integrable (lamMinus γ s) μ ∧ Integrable (lamPlus γ s) μ :=
    fun s hs ↦ hsys.state_traj.lam_integrable hthM.le hkapM hμM hthP.le hkapP hμP
      (fun v hv ↦ (hHM1 v hv).1) (fun v hv ↦ (hHP1 v hv).1) hs
  have hzmM : ∀ ω, stoppingCountingProcess γ.sellTimes 0 ω = 0 := fun ω ↦
    stoppingCountingProcess_zero_eq_zero_of_pos fun k ↦ hsys.state_traj.strat_pos.1 k ω
  have hzmP : ∀ ω, stoppingCountingProcess γ.buyTimes 0 ω = 0 := fun ω ↦
    stoppingCountingProcess_zero_eq_zero_of_pos fun j ↦ hsys.state_traj.strat_pos.2 j ω
  have hmono_aux (τ : ℕ → Ω → WithTop ℝ) (hfin : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < τ k ω) :
      ∀ ω, MonotoneOn (fun u ↦ stoppingCountingProcess τ u ω) (Icc 0 T) := by
    intro ω u _ v hv huv
    dsimp only
    obtain ⟨M, hM⟩ := hfin ω
    rw [stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (huv.trans hv.2)) (hM k hk),
        stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hv.2) (hM k hk)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans (WithTop.coe_le_coe.mpr huv)) h2
    · norm_num
    · exact le_rfl
  obtain ⟨_, hNM_L2, _, hNM_sq⟩ := hM2 hlm0 hT_mem hsys.state_traj.int_minus
    hsys.state_traj.orderly_minus hsys.state_traj.pos_minus hsys.state_traj.count_minus
    hzmM (hmono_aux γ.sellTimes hsys.state_traj.h_stM) hHM1 hHM2
    (fun s hs ↦ (hlam_i s hs).1) hsys.state_traj.sde_minus
  obtain ⟨_, hNP_L2, _, hNP_sq⟩ := hP2 hlp0 hT_mem hsys.state_traj.int_plus
    hsys.state_traj.orderly_plus hsys.state_traj.pos_plus hsys.state_traj.count_plus
    hzmP (hmono_aux γ.buyTimes hsys.state_traj.h_stP) hHP1 hHP2
    (fun s hs ↦ (hlam_i s hs).2) hsys.state_traj.sde_plus
  let KT : Ω → ℝ := fun ω ↦ NPlus γ T ω + NMinus γ T ω +
    stoppingCountingProcess γ.buyTimes T ω + stoppingCountingProcess γ.sellTimes T ω
  let Pbar : Ω → ℝ := fun ω ↦ |e.p| + 2 * |e.d| + (1 / 2) * Ustar * KT ω
  have hKT_nn : ∀ ω, 0 ≤ KT ω := by
    intro ω; dsimp only [KT]
    have hnp : 0 ≤ NPlus γ T ω := by
      rw [hsys.state_traj.count_plus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_plus ω) T]
      positivity
    have hnm : 0 ≤ NMinus γ T ω := by
      rw [hsys.state_traj.count_minus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_minus ω) T]
      positivity
    have hhp := stoppingCountingProcess_nonneg γ.buyTimes T ω
    have hhm := stoppingCountingProcess_nonneg γ.sellTimes T ω
    positivity
  have hPbar_nn : ∀ ω, 0 ≤ Pbar ω := fun ω ↦ by
    dsimp only [Pbar]; have := hKT_nn ω; positivity
  have hPu_le_Pbar : ∀ u ∈ Icc 0 T, ∀ ω, |P γ u ω| ≤ Pbar ω := by
    intro u hu ω
    obtain ⟨_, _, _, _, _, hPu_le⟩ := hsys.state_traj.pathwise_bounds hr hρ hu ω
    have hnp_m : NPlus γ u ω ≤ NPlus γ T ω := by
      rw [hsys.state_traj.count_plus u hu.1 ω, hsys.state_traj.count_plus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_plus ω) u,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_plus ω) T]
      exact_mod_cast epochCount_mono (hsys.state_traj.orderly_plus ω) hu.2
    have hnm_m : NMinus γ u ω ≤ NMinus γ T ω := by
      rw [hsys.state_traj.count_minus u hu.1 ω, hsys.state_traj.count_minus T hT ω,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_minus ω) u,
        seqCountingProcess_eq_epochCount (hsys.state_traj.orderly_minus ω) T]
      exact_mod_cast epochCount_mono (hsys.state_traj.orderly_minus ω) hu.2
    have hhp_m := stoppingCountingProcess_mono_time hfinB ω hu.2
    have hhm_m := stoppingCountingProcess_mono_time hfinS ω hu.2
    have hK_m : NPlus γ u ω + NMinus γ u ω + stoppingCountingProcess γ.buyTimes u ω +
        stoppingCountingProcess γ.sellTimes u ω ≤ KT ω := by
      dsimp only [KT]; linarith only [hnp_m, hnm_m, hhp_m, hhm_m]
    have hmul := mul_le_mul_of_nonneg_left hK_m (by positivity : 0 ≤ (1 / 2) * Ustar)
    dsimp only [Pbar, Ustar] at hPu_le hmul ⊢
    linarith only [hPu_le, hmul]
  let domSell : Ω → ℝ := fun ω ↦
    PhiB * ((1 / 2) * (Pbar ω) ^ 2 + (1 / 2) * (stoppingCountingProcess γ.sellTimes T ω) ^ 2)
  have hsell_pt : ∀ ω, stoppingSumFrom γ.sellTimes
      (fun k ω' ↦ execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω').untopA ω')
        (γ.sellSizes k ω') - c) t T ω ≤ domSell ω := by
    intro ω
    have h1 : stoppingSumFrom γ.sellTimes
        (fun k ω' ↦ execRevenueBid fB (preJumpBestBid (P γ) (S γ) (γ.sellTimes k ω').untopA ω')
          (γ.sellSizes k ω') - c) t T ω ≤
        (PhiB * Pbar ω) * stoppingCountingProcess γ.sellTimes T ω := by
      refine stoppingSumFrom_le_mul_counting_of_le hfinS t T
        (mul_nonneg hPhiB_nn (hPbar_nn ω)) fun k hge hle ↦ ?_
      have hne : γ.sellTimes k ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      set u := (γ.sellTimes k ω).untopA
      have hu_pos : 0 < u := by
        cases hν : γ.sellTimes k ω with
        | top => exact absurd hν hne
        | coe r =>
          have huntop : u = r := by
            dsimp only [u]; rw [hν, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          rw [huntop]; exact WithTop.coe_lt_coe.mp (hν ▸ hsys.state_traj.strat_pos.1 k ω)
      have hu_le : u ≤ T := by
        cases hν : γ.sellTimes k ω with
        | top => exact absurd hν hne
        | coe r =>
          have huntop : u = r := by
            dsimp only [u]; rw [hν, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          rw [huntop]; exact WithTop.coe_le_coe.mp (hν ▸ hle)
      have hb_nn := (hsys.preJump_quotes_nonneg hr.le hρ.le hδ hu_pos hu_le ω).1
      have hξ_nn := ((isAdmissibleStrategy_iff.mp hadm).2.2.2.2.2.2.2.2.2.1 k ω).1
      have hrev := execRevenueBid_le_mul_of_nonneg hbook hb_nn hξ_nn
      have hξ_adm := (isDynamicallyAdmissibleBidSizes_iff.mp hdyn) k ω hge hle
      have hpre_b_le : cumLiquidityBid fB (preJumpBestBid (P γ) (S γ) u ω) ≤ PhiB :=
        (cumLiquidityBid_bounds hbook le_rfl).2.2
      have hmin_le : min (γ.sellSizes k ω) PhiB ≤ PhiB := min_le_right _ _
      have hbu_le : preJumpBestBid (P γ) (S γ) u ω ≤ Pbar ω :=
        preJumpBestBid_le_of_on_Ico hu_pos
          (fun v hv ↦ hPu_le_Pbar v ⟨hv.1, hv.2.trans hu_le⟩ ω)
          (fun v hv ↦ hδ.trans
            (hsys.state_traj.pathwise_bounds hr hρ ⟨hv.1, hv.2.trans hu_le⟩ ω).1)
      have hmul1 : preJumpBestBid (P γ) (S γ) u ω * min (γ.sellSizes k ω) PhiB ≤
          preJumpBestBid (P γ) (S γ) u ω * PhiB :=
        mul_le_mul_of_nonneg_left hmin_le hb_nn
      have hmul2 : preJumpBestBid (P γ) (S γ) u ω * PhiB ≤ Pbar ω * PhiB :=
        mul_le_mul_of_nonneg_right hbu_le hPhiB_nn
      linarith only [hrev, hc, hmul1, hmul2, mul_comm PhiB (Pbar ω)]
    have hyoung : Pbar ω * stoppingCountingProcess γ.sellTimes T ω ≤
        (1 / 2) * (Pbar ω) ^ 2 + (1 / 2) * (stoppingCountingProcess γ.sellTimes T ω) ^ 2 := by
      have := sq_nonneg (Pbar ω - stoppingCountingProcess γ.sellTimes T ω)
      nlinarith only [this]
    have hmul_y := mul_le_mul_of_nonneg_left hyoung hPhiB_nn
    dsimp only [domSell]
    linarith only [h1, hmul_y, mul_assoc PhiB (Pbar ω) (stoppingCountingProcess γ.sellTimes T ω)]
  have hPbar_L2 : MemLp Pbar 2 μ := by
    have hKT_L2 : MemLp KT 2 μ :=
      (((hNP_L2.add hNM_L2).add (hHP2 T hT_mem).1).add (hHM2 T hT_mem).1)
    exact (memLp_const (|e.p| + 2 * |e.d|)).add (hKT_L2.const_mul ((1 / 2) * Ustar))
  have hdomSell_int : Integrable domSell μ :=
    ((hPbar_L2.integrable_sq.const_mul (1 / 2)).add
      ((hHM2 T hT_mem).1.integrable_sq.const_mul (1 / 2))).const_mul PhiB
  have hdomSell_E : ∫ ω, domSell ω ∂μ ≤ C_sell * R_norm := by
    let sumSqT : Ω → ℝ := fun ω ↦
      (NPlus γ T ω) ^ 2 + (NMinus γ T ω) ^ 2 +
      (stoppingCountingProcess γ.buyTimes T ω) ^ 2 +
      (stoppingCountingProcess γ.sellTimes T ω) ^ 2
    have hsumSqT_int : Integrable sumSqT μ :=
      (((hNP_L2.integrable_sq.add hNM_L2.integrable_sq).add
        (hHP2 T hT_mem).1.integrable_sq).add (hHM2 T hT_mem).1.integrable_sq)
    have hPbar_sq_pt : ∀ ω, (Pbar ω) ^ 2 ≤
        (3 * e.p ^ 2 + 12 * e.d ^ 2) + 3 * Ustar ^ 2 * sumSqT ω := by
      intro ω
      have h3 := sq_add_three_le |e.p| (2 * |e.d|) ((1 / 2) * Ustar * KT ω)
      have hK4 := sq_add_four_le (NPlus γ T ω) (NMinus γ T ω)
        (stoppingCountingProcess γ.buyTimes T ω) (stoppingCountingProcess γ.sellTimes T ω)
      have hmul : 3 * ((1 / 2) * Ustar * KT ω) ^ 2 ≤ 3 * Ustar ^ 2 * sumSqT ω := by
        have h_eq : 3 * ((1 / 2) * Ustar * KT ω) ^ 2 = (3 / 4) * Ustar ^ 2 * (KT ω) ^ 2 := by ring
        have h_ineq := mul_le_mul_of_nonneg_left hK4 (by positivity : 0 ≤ (3 / 4) * Ustar ^ 2)
        dsimp only [KT, sumSqT] at h_eq ⊢
        linarith only [h_eq, h_ineq]
      have h3' : 3 * |e.p| ^ 2 + 3 * (2 * |e.d|) ^ 2 = 3 * e.p ^ 2 + 12 * e.d ^ 2 := by
        rw [sq_abs, mul_pow, sq_abs]; ring
      dsimp only [Pbar]; linarith only [h3, hmul, h3']
    have hEPbar_sq : ∫ ω, (Pbar ω) ^ 2 ∂μ ≤
        (3 * e.p ^ 2 + 12 * e.d ^ 2) +
        3 * Ustar ^ 2 * (C2_tHP * (1 + e.lamPlus ^ 2) + C2_tHM * (1 + e.lamMinus ^ 2) +
          2 * H2Bar) := by
      have hdomP_int : Integrable (fun ω ↦ (3 * e.p ^ 2 + 12 * e.d ^ 2) +
          3 * Ustar ^ 2 * sumSqT ω) μ :=
        (integrable_const _).add (hsumSqT_int.const_mul (3 * Ustar ^ 2))
      have hmono := integral_mono hPbar_L2.integrable_sq hdomP_int hPbar_sq_pt
      rw [integral_add (f := fun _ ↦ 3 * e.p ^ 2 + 12 * e.d ^ 2)
          (g := fun ω ↦ 3 * Ustar ^ 2 * sumSqT ω)
          (integrable_const _) (hsumSqT_int.const_mul (3 * Ustar ^ 2)),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
      have hEsum : ∫ ω, sumSqT ω ∂μ ≤
          C2_tHP * (1 + e.lamPlus ^ 2) + C2_tHM * (1 + e.lamMinus ^ 2) + 2 * H2Bar := by
        dsimp only [sumSqT]
        rw [integral_add
            (f := fun ω ↦ (NPlus γ T ω) ^ 2 + (NMinus γ T ω) ^ 2 +
              (stoppingCountingProcess γ.buyTimes T ω) ^ 2)
            (g := fun ω ↦ (stoppingCountingProcess γ.sellTimes T ω) ^ 2)
            ((hNP_L2.integrable_sq.add hNM_L2.integrable_sq).add (hHP2 T hT_mem).1.integrable_sq)
            (hHM2 T hT_mem).1.integrable_sq,
          integral_add (f := fun ω ↦ (NPlus γ T ω) ^ 2 + (NMinus γ T ω) ^ 2)
            (g := fun ω ↦ (stoppingCountingProcess γ.buyTimes T ω) ^ 2)
            (hNP_L2.integrable_sq.add hNM_L2.integrable_sq) (hHP2 T hT_mem).1.integrable_sq,
          integral_add (f := fun ω ↦ (NPlus γ T ω) ^ 2) (g := fun ω ↦ (NMinus γ T ω) ^ 2)
            hNP_L2.integrable_sq hNM_L2.integrable_sq]
        linarith only [hNP_sq, hNM_sq, (hHP2 T hT_mem).2, (hHM2 T hT_mem).2]
      have hmul := mul_le_mul_of_nonneg_left hEsum (by positivity : 0 ≤ 3 * Ustar ^ 2)
      linarith only [hmono, hmul]
    dsimp only [domSell]
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ (1 / 2) * (Pbar ω) ^ 2)
        (g := fun ω ↦ (1 / 2) * (stoppingCountingProcess γ.sellTimes T ω) ^ 2)
        (hPbar_L2.integrable_sq.const_mul (1 / 2))
        ((hHM2 T hT_mem).1.integrable_sq.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
    dsimp only [C_sell]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hPhiB_nn
    have hHM_sq := (hHM2 T hT_mem).2
    have hpd_le : (1 / 2) * (3 * e.p ^ 2 + 12 * e.d ^ 2) ≤ 8 * R_norm := by
      dsimp only [R_norm]; rw [MarketState.sqNorm_apply]
      linarith only [sq_nonneg e.p, sq_nonneg e.d, sq_nonneg e.s, sq_nonneg e.lamMinus,
        sq_nonneg e.lamPlus, sq_nonneg (i : ℝ)]
    have hlp_le : 1 + e.lamPlus ^ 2 ≤ R_norm := by
      dsimp only [R_norm]; rw [MarketState.sqNorm_apply]
      linarith only [sq_nonneg e.p, sq_nonneg e.d, sq_nonneg e.s, sq_nonneg e.lamMinus,
        sq_nonneg (i : ℝ)]
    have hlm_le : 1 + e.lamMinus ^ 2 ≤ R_norm := by
      dsimp only [R_norm]; rw [MarketState.sqNorm_apply]
      linarith only [sq_nonneg e.p, sq_nonneg e.d, sq_nonneg e.s, sq_nonneg e.lamPlus,
        sq_nonneg (i : ℝ)]
    have h1_le : 1 ≤ R_norm := by
      dsimp only [R_norm]; have := e.sqNorm_nonneg
      linarith only [sq_nonneg (i : ℝ), this]
    have hm1 := mul_le_mul_of_nonneg_left hlp_le (by positivity : 0 ≤ 2 * Ustar ^ 2 * C2_tHP)
    have hm2 := mul_le_mul_of_nonneg_left hlm_le (by positivity : 0 ≤ 2 * Ustar ^ 2 * C2_tHM)
    have hm3 := mul_le_mul_of_nonneg_left h1_le
      (by positivity : 0 ≤ 4 * Ustar ^ 2 * H2Bar + (1 / 2) * H2Bar)
    have h32_P : 0 ≤ Ustar ^ 2 * C2_tHP * (1 + e.lamPlus ^ 2) := by positivity
    have h32_M : 0 ≤ Ustar ^ 2 * C2_tHM * (1 + e.lamMinus ^ 2) := by positivity
    have h32_H : 0 ≤ Ustar ^ 2 * H2Bar := by positivity
    linarith only [hEPbar_sq, hHM_sq, hpd_le, hm1, hm2, hm3, h32_P, h32_M, h32_H]
  -- 5. Terminal liquidation bound at T
  obtain ⟨_, hIT_L2, _, hIT_sq⟩ := hInv i ht.1 ht.2 le_rfl hsys.int_opt_bid hsys.int_opt_ask
    hsys.orderly_opt_bid hsys.pos_opt_bid hsys.count_opt_bid
    hsys.orderly_opt_ask hsys.pos_opt_ask hsys.count_opt_ask hrb_le hra_le
  obtain ⟨hET_sq_int, hPT_L2, _, _, hET_sq⟩ := hState2 hT_mem hsys.state_traj
    hHM1 hHP1 hHM2 hHP2
  have hIT_coe_eq : ∀ ω, (optionInventoryInt i (Nb γ) (Na γ) t T ω : ℝ) =
      optionInventoryProcess i (Nb γ) (Na γ) t T ω :=
    optionInventoryInt_coe_eq_of_orderly ht.1 ht.2 hsys.orderly_opt_bid hsys.count_opt_bid
      hsys.orderly_opt_ask hsys.count_opt_ask i
  let domLiq : Ω → ℝ := fun ω ↦
    PhiB * (1 / 2 + (1 / 2) * (P γ T ω) ^ 2) +
    Cφ * (|optionInventoryProcess i (Nb γ) (Na γ) t T ω| +
      |optionInventoryProcess i (Nb γ) (Na γ) t T ω| * |P γ T ω|)
  have hopt_T := option_payoff_L1_and_abs_bound hφ hIT_L2 hPT_L2
  have hdomLiq_int : Integrable domLiq μ :=
    (((integrable_const (1 / 2)).add (hPT_L2.integrable_sq.const_mul (1 / 2))).const_mul
      PhiB).add hopt_T.1
  have hliq_pt : ∀ ω, liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω) ≤ domLiq ω := by
    intro ω
    rcases hsys.quotes_nonneg hr.le hρ.le hδ hT_mem ω with ⟨hbT_nn, haT_nn⟩
    have hliq1 := liquidationValue_le_cumLiquidityBid_mul_add_of_nonneg_quotes hbook hφ
      (underlyingInventoryProcess q γ t T ω) (optionInventoryInt i (Nb γ) (Na γ) t T ω)
      hbT_nn haT_nn
    rw [hIT_coe_eq ω] at hliq1
    have hST_nn : 0 ≤ S γ T ω := hδ.trans (hsys.state_traj.pathwise_bounds hr hρ hT_mem ω).1
    have hbT_le : bestBid (P γ T ω) (S γ T ω) ≤ 1 / 2 + (1 / 2) * (P γ T ω) ^ 2 := by
      rw [bestBid_apply]
      have hsq := sq_nonneg (P γ T ω - 1)
      linarith only [hsq, hST_nn]
    have hmul := mul_le_mul_of_nonneg_left hbT_le hPhiB_nn
    dsimp only [domLiq]
    linarith only [hliq1, hmul]
  have hdomLiq_E : ∫ ω, domLiq ω ∂μ ≤ C_liq * R_norm := by
    have hIT_sq' : ∫ ω, (optionInventoryProcess i (Nb γ) (Na γ) t T ω) ^ 2 ∂μ ≤
        C2_I * (1 + (i : ℝ) ^ 2) := by simpa only [sq_abs] using hIT_sq
    have hPT_le_E : ∫ ω, (P γ T ω) ^ 2 ∂μ ≤ C2_E * (1 + e.sqNorm) := by
      refine (integral_mono hPT_L2.integrable_sq hET_sq_int fun ω ↦ ?_).trans hET_sq
      simp only [marketStateProcess_apply, MarketState.sqNorm_apply]
      linarith only [sq_nonneg (D γ T ω), sq_nonneg (S γ T ω),
        sq_nonneg (lamMinus γ T ω), sq_nonneg (lamPlus γ T ω)]
    dsimp only [domLiq]
    rw [integral_add
        (f := fun ω ↦ PhiB * (1 / 2 + (1 / 2) * (P γ T ω) ^ 2))
        (g := fun ω ↦ Cφ * (|optionInventoryProcess i (Nb γ) (Na γ) t T ω| +
          |optionInventoryProcess i (Nb γ) (Na γ) t T ω| * |P γ T ω|))
        (((integrable_const (1 / 2)).add (hPT_L2.integrable_sq.const_mul (1 / 2))).const_mul PhiB)
        hopt_T.1,
      integral_const_mul,
      integral_add (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun ω ↦ (1 / 2) * (P γ T ω) ^ 2)
        (integrable_const (1 / 2)) (hPT_L2.integrable_sq.const_mul (1 / 2)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hpart1 : PhiB * (1 / 2 + (1 / 2) * ∫ ω, (P γ T ω) ^ 2 ∂μ) ≤
        PhiB * (1 / 2 + (1 / 2) * C2_E) * R_norm := by
      have h_in : 1 / 2 + (1 / 2) * ∫ ω, (P γ T ω) ^ 2 ∂μ ≤
          (1 / 2 + (1 / 2) * C2_E) * R_norm := by
        dsimp only [R_norm]
        have hn1 : 0 ≤ (1 / 2 : ℝ) * ((i : ℝ) ^ 2 + e.sqNorm) := by
          have := e.sqNorm_nonneg; positivity
        have hn2 : 0 ≤ (1 / 2) * C2_E * (i : ℝ) ^ 2 := by positivity
        linarith only [hPT_le_E, hn1, hn2]
      have hmul := mul_le_mul_of_nonneg_left h_in hPhiB_nn
      linarith only [hmul, mul_assoc PhiB (1 / 2 + (1 / 2) * C2_E) R_norm]
    have hpart2 : ∫ ω, Cφ * (|optionInventoryProcess i (Nb γ) (Na γ) t T ω| +
        |optionInventoryProcess i (Nb γ) (Na γ) t T ω| * |P γ T ω|) ∂μ ≤
        Cφ * (1 / 2 + C2_I + (1 / 2) * C2_E) * R_norm := by
      refine hopt_T.2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCφ_pos.le
      dsimp only [R_norm]
      have hn1 : 0 ≤ (1 / 2 : ℝ) * ((i : ℝ) ^ 2 + e.sqNorm) := by
        have := e.sqNorm_nonneg; positivity
      have hn2 : 0 ≤ C2_I * e.sqNorm := by have := e.sqNorm_nonneg; positivity
      have hn3 : 0 ≤ (1 / 2) * C2_E * (i : ℝ) ^ 2 := by positivity
      linarith only [hIT_sq', hPT_le_E, hn1, hn2, hn3]
    dsimp only [C_liq]
    linarith only [hpart1, hpart2]
  -- 6. Combine all four components a.e.
  let ubFun : Ω → ℝ := fun ω ↦
    (∫ u in Ioc t T, domFlow u ω) + domSell ω + domLiq ω
  have hub_int : Integrable ubFun μ := (hdomFlow_int.add hdomSell_int).add hdomLiq_int
  have hub_ae : (fun ω ↦ reducedPathPayoff fB fA φ lamB lamA g h c q i
      (P γ) (S γ) E (Nb γ) (Na γ) γ t T ω) ≤ᵐ[μ] ubFun := by
    filter_upwards [hflow_ae] with ω hfl
    dsimp only [ubFun]
    rw [reducedPathPayoff_apply, underlyingImpulseCash_apply]
    have hbuy_w := hbuy_nonpos ω
    have hsell_w := hsell_pt ω
    have hpen_w := hpen_nn ω
    have hliq_w := hliq_pt ω
    linarith only [hfl, hbuy_w, hsell_w, hpen_w, hliq_w]
  have hpay_int := hsys.payoff_integrable ht hHawkes hμM hμP hr hρ hδ hlam hφ hg hh hadm hopt
    hH1Bar hH2Bar hHM1 hHP1 hHM2 hHP2
  rw [reducedObjective_apply]
  have hint_mono := integral_mono_ae hpay_int hub_int hub_ae
  have hub_eval : ∫ ω, ubFun ω ∂μ =
      (∫ ω, (∫ u in Ioc t T, domFlow u ω) ∂μ) + (∫ ω, domSell ω ∂μ) + (∫ ω, domLiq ω ∂μ) := by
    dsimp only [ubFun]
    rw [integral_add (f := fun ω ↦ (∫ u in Ioc t T, domFlow u ω) + domSell ω) (g := domLiq)
        (hdomFlow_int.add hdomSell_int) hdomLiq_int,
      integral_add (f := fun ω ↦ ∫ u in Ioc t T, domFlow u ω) (g := domSell)
        hdomFlow_int hdomSell_int]
  have hCp_ge : C_flow * R_norm + C_sell * R_norm + C_liq * R_norm ≤ C_plus * R_norm := by
    dsimp only [C_plus]; nlinarith only [hR_nn]
  linarith only [hint_mono, hub_eval, hflow_E_le, hdomSell_E, hdomLiq_E, hCp_ge]

/-- **Repaired Proposition A.3 (Finiteness and quadratic upper bound for `reducedValueFun`)**
(`\label{PROP:market_making_upper_bound_value_function}`, `main.tex` lines 1839–1919):
Over any subset `𝒜 ⊆ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar` whose elements
satisfy dynamic bid-size admissibility, option-flow integrability, and `IsControlledMarketSystem`,
the set of expected reduced objectives is `BddAbove`, and if `𝒜` is nonempty then
`reducedValueFun ... 𝒜 t T ≤ C_plus * (1 + i² + e.sqNorm)`. -/
theorem reducedValueFun_bddAbove_and_upper_bound
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c T Cb lamBBar lamABar Clam
      Cφ Cg Ch H1Bar H2Bar : ℝ}
    (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (hb : IsLinearGrowthRefPrice b T Cb)
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ)
    (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch)
    (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar) :
    ∃ C_plus : ℝ, 0 < C_plus ∧
      ∀ {t q : ℝ} {i : ℤ} {e : MarketState} {𝒜 : Set (OptionUnderlyingStrategy Ω)}
        {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ},
        t ∈ Icc 0 T →
        𝒜 ⊆ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar →
        (∀ γ ∈ 𝒜, IsDynamicallyAdmissibleBidSizes fB (P γ) (S γ) γ t T) →
        (∀ γ ∈ 𝒜, IsOptionFlowIntegrable μ lamB lamA
          (marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ)) γ t T) →
        (∀ γ ∈ 𝒜, IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ) →
        BddAbove ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i P S
          (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
          Nb Na γ t T) '' 𝒜) ∧
        (𝒜.Nonempty →
          reducedValueFun μ fB fA φ lamB lamA g h c q i P S
            (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
            Nb Na 𝒜 t T ≤ C_plus * (1 + (i : ℝ) ^ 2 + e.sqNorm)) := by
  obtain ⟨C_plus, hCp_pos, hub⟩ := reducedObjective_upper_bound_of_intervention_moments
    (ℱ := ℱ) (μ := μ) hT hc hbook hHawkes hμM hμP hr hρ hδ hη hb hlam hφ hg hh hH1Bar hH2Bar
  refine ⟨C_plus, hCp_pos, ?_⟩
  intro t q i e 𝒜 P D S lamMinus lamPlus NMinus NPlus Nb Na
    τMinus τPlus markMinus markPlus τb τa ht hsub hdyn hopt hsys
  have hbdd : BddAbove ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i P S
      (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
      Nb Na γ t T) '' 𝒜) := by
    refine ⟨C_plus * (1 + (i : ℝ) ^ 2 + e.sqNorm), ?_⟩
    rintro y ⟨γ, hγ, rfl⟩
    exact hub ht (hsub hγ) (hdyn γ hγ) (hopt γ hγ) (hsys γ hγ)
  refine ⟨hbdd, fun hne ↦ ?_⟩
  rw [reducedValueFun_apply]
  refine csSup_le (hne.image _) ?_
  rintro y ⟨γ, hγ, rfl⟩
  exact hub ht (hsub hγ) (hdyn γ hγ) (hopt γ hγ) (hsys γ hγ)

/-- **Repaired Theorem 3.1 (Well-posedness and two-sided quadratic bounds of `v` and `ṽ`)**
(`\label{TH:market_making_well_posedness_single}`, `main.tex` lines 754–764):
Under Assumptions 2.1–2.6 with `0 ≤ c` and uniform intervention-moment bounds `H1Bar, H2Bar ≥ 0`,
there exist constants `C_minus, C_plus > 0` depending only on `T`, the model parameters, and
`(H1Bar, H2Bar)` such that on `𝒜 := controlledBoundedAdmissibleSet ...` across the full admissible
domain `-totalLiquidityAsk fA < q` (without any upper cutoff `q ≤ Φ_A(+∞)`), whenever the passive
no-impulse strategy `passiveNoImpulseStrategy Ω 0` yields a controlled market system `hsys0`, `𝒜`
is nonempty, both the reduced and controlled objectives are `BddAbove`, `fullValueFun` equals
`x + reducedValueFun`, and both `v` and `ṽ` satisfy the two-sided quadratic growth bounds. -/
theorem valueFunction_wellPosed_bounds
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c T Cb lamBBar lamABar Clam
      Cφ Cg Ch H1Bar H2Bar : ℝ}
    (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (hb : IsLinearGrowthRefPrice b T Cb)
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ)
    (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch)
    (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar) :
    ∃ C_minus C_plus : ℝ, 0 < C_minus ∧ 0 < C_plus ∧
      ∀ {t x q : ℝ} {i : ℤ} {e : MarketState}
        {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ},
        let 𝒜 := controlledBoundedAdmissibleSet ℱ μ fB fA φ lamB lamA g h
          θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e H1Bar H2Bar
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
        let E := fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ')
        t ∈ Icc 0 T → -totalLiquidityAsk fA < q →
        IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
          (passiveNoImpulseStrategy Ω 0) →
        𝒜.Nonempty ∧
        BddAbove ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i P S E Nb Na γ t T) ''
          𝒜) ∧
        BddAbove ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T) ''
          𝒜) ∧
        -C_minus * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) ≤
          reducedValueFun μ fB fA φ lamB lamA g h c q i P S E Nb Na 𝒜 t T ∧
        reducedValueFun μ fB fA φ lamB lamA g h c q i P S E Nb Na 𝒜 t T ≤
          C_plus * (1 + (i : ℝ) ^ 2 + e.sqNorm) ∧
        fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T =
          x + reducedValueFun μ fB fA φ lamB lamA g h c q i P S E Nb Na 𝒜 t T ∧
        x - C_minus * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) ≤
          fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T ∧
        fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T ≤
          x + C_plus * (1 + (i : ℝ) ^ 2 + e.sqNorm) := by
  obtain ⟨C_minus, hCm_pos, hlb⟩ := lower_bound_value_function (ℱ := ℱ) (μ := μ)
    hT hbook hHawkes hμM hμP hr hρ hδ hη hlam hφ hg hh
  obtain ⟨C_plus, hCp_pos, hub⟩ := reducedValueFun_bddAbove_and_upper_bound (ℱ := ℱ) (μ := μ)
    hT hc hbook hHawkes hμM hμP hr hρ hδ hη hb hlam hφ hg hh hH1Bar hH2Bar
  refine ⟨C_minus, C_plus, hCm_pos, hCp_pos, ?_⟩
  intro t x q i e P D S lamMinus lamPlus NMinus NPlus Nb Na
    τMinus τPlus markMinus markPlus τb τa 𝒜 E ht hq_gt hsys0
  have hcumB : 0 ≤ cumLiquidityBid fB (bestBid e.p e.s) :=
    cumLiquidityBid_nonneg hbook.integrable _
  have htotA : 0 ≤ totalLiquidityAsk fA := totalLiquidityAsk_nonneg hbook.integrable
  have hbm0 : passiveNoImpulseStrategy Ω 0 ∈
      boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar :=
    passiveNoImpulseStrategy_mem_boundedMomentAdmissibleSet le_rfl hcumB hq_gt htotA hH1Bar hH2Bar
  have hdyn0 : IsDynamicallyAdmissibleBidSizes fB (P (passiveNoImpulseStrategy Ω 0))
      (S (passiveNoImpulseStrategy Ω 0)) (passiveNoImpulseStrategy Ω 0) t T := by
    rw [isDynamicallyAdmissibleBidSizes_iff]
    intro k ω _ hle
    simp only [passiveNoImpulseStrategy_sellTimes] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top T))
  have hopt0 : IsOptionFlowIntegrable μ lamB lamA (E (passiveNoImpulseStrategy Ω 0))
      (passiveNoImpulseStrategy Ω 0) t T :=
    isOptionFlowIntegrable_passiveNoImpulseStrategy ht hHawkes hμM hμP hr hρ hδ le_rfl hq_gt
      hlam hsys0
  have hmem0 : passiveNoImpulseStrategy Ω 0 ∈ 𝒜 := ⟨hbm0, hdyn0, hopt0, hsys0⟩
  have hne : 𝒜.Nonempty := ⟨passiveNoImpulseStrategy Ω 0, hmem0⟩
  have hsub : 𝒜 ⊆ boundedMomentAdmissibleSet ℱ μ fB fA T e.p e.s q H1Bar H2Bar :=
    fun _ hγ ↦ hγ.1
  have hdyn : ∀ γ ∈ 𝒜, IsDynamicallyAdmissibleBidSizes fB (P γ) (S γ) γ t T :=
    fun _ hγ ↦ hγ.2.1
  have hopt : ∀ γ ∈ 𝒜, IsOptionFlowIntegrable μ lamB lamA (E γ) γ t T :=
    fun _ hγ ↦ hγ.2.2.1
  have hsys : ∀ γ ∈ 𝒜, IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa γ :=
    fun _ hγ ↦ hγ.2.2.2
  obtain ⟨hbdd_red, hub_val⟩ := hub ht hsub hdyn hopt hsys
  have hlb_val := hlb ht le_rfl hq_gt hmem0 hbdd_red hsys0
  have hub_val' := hub_val hne
  have hpt_eq : ∀ γ ∈ 𝒜,
      controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T =
      x + reducedObjective μ fB fA φ lamB lamA g h c q i P S E Nb Na γ t T := by
    intro γ hγ
    obtain ⟨hHM1, hHP1, hHM2, hHP2⟩ := sub_time_moments_of_admissible (hsub hγ)
    exact (hsys γ hγ).controlledObjective_eq_add_reducedObjective x ht hHawkes hμM hμP hr hρ hδ
      hlam hφ hg hh (mem_boundedMomentAdmissibleSet_iff.mp (hsub hγ)).1 (hopt γ hγ)
      hH1Bar hH2Bar hHM1 hHP1 hHM2 hHP2
  have hbdd_ctrl : BddAbove ((fun γ ↦
      controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T) '' 𝒜) := by
    rcases hbdd_red with ⟨M, hM⟩
    refine ⟨x + M, ?_⟩
    rintro y ⟨γ, hγ, rfl⟩
    dsimp only
    rw [hpt_eq γ hγ]
    exact add_le_add_right (hM ⟨γ, hγ, rfl⟩) x
  have hfull_eq : fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T =
      x + reducedValueFun μ fB fA φ lamB lamA g h c q i P S E Nb Na 𝒜 t T := by
    have h_ex := fun γ hγ ↦
      (hsys γ hγ).optIntensity_prod_measurable ht.1 ht.2 hHawkes hμM hμP
        (mem_boundedMomentAdmissibleSet_iff.mp (hsub hγ)).1
        (fun s hs ↦ (sub_time_moments_of_admissible (hsub hγ)).1 s hs |>.1)
        (fun s hs ↦ (sub_time_moments_of_admissible (hsub hγ)).2.1 s hs |>.1)
    have h_imp := fun γ hγ ↦
      (hsys γ hγ).underlyingImpulseCash_integrable ht hHawkes hμM hμP hr hρ hδ
        (mem_boundedMomentAdmissibleSet_iff.mp (hsub hγ)).1 hH1Bar hH2Bar
        (sub_time_moments_of_admissible (hsub hγ)).1
        (sub_time_moments_of_admissible (hsub hγ)).2.1
        (sub_time_moments_of_admissible (hsub hγ)).2.2.1
        (sub_time_moments_of_admissible (hsub hγ)).2.2.2
    have h_liq := fun γ hγ ↦
      (hsys γ hγ).liquidation_integrable ht hHawkes hμM hμP hr hρ hδ hlam hφ
        (mem_boundedMomentAdmissibleSet_iff.mp (hsub hγ)).1 hH1Bar hH2Bar
        (sub_time_moments_of_admissible (hsub hγ)).1
        (sub_time_moments_of_admissible (hsub hγ)).2.1
        (sub_time_moments_of_admissible (hsub hγ)).2.2.1
        (sub_time_moments_of_admissible (hsub hγ)).2.2.2
    have h_pen := fun γ hγ ↦
      ((hsys γ hγ).penalty_integrable ht hHawkes hμM hμP hr hρ hδ hlam hg hh
        (mem_boundedMomentAdmissibleSet_iff.mp (hsub hγ)).1 hH1Bar hH2Bar
        (sub_time_moments_of_admissible (hsub hγ)).1
        (sub_time_moments_of_admissible (hsub hγ)).2.1
        (sub_time_moments_of_admissible (hsub hγ)).2.2.1
        (sub_time_moments_of_admissible (hsub hγ)).2.2.2).1
    exact fullValueFun_eq_add_reducedValueFun μ fB fA φ lamB lamA g h x c q i τb τa P S E
      Nb Na 𝒜 ht.1 ht.2 hne
      (fun γ hγ ↦ (mem_boundedMomentAdmissibleSet_iff.mp (hsub hγ)).1)
      (fun γ hγ ↦ (hsys γ hγ).int_opt_bid) (fun γ hγ ↦ (hsys γ hγ).int_opt_ask)
      (fun γ hγ ↦ (hsys γ hγ).orderly_opt_bid) (fun γ hγ ↦ (hsys γ hγ).orderly_opt_ask)
      (fun γ hγ ↦ (hsys γ hγ).count_opt_bid) (fun γ hγ ↦ (hsys γ hγ).count_opt_ask)
      (fun γ hγ ↦ (h_ex γ hγ).1) (fun γ hγ ↦ (h_ex γ hγ).2)
      (fun γ hγ ↦ (hopt γ hγ).1) (fun γ hγ ↦ (hopt γ hγ).2.1)
      (fun γ hγ ↦ (hopt γ hγ).2.2.1) (fun γ hγ ↦ (hopt γ hγ).2.2.2)
      h_imp h_liq h_pen hbdd_red
  refine ⟨hne, hbdd_red, hbdd_ctrl, hlb_val, hub_val', hfull_eq, ?_, ?_⟩
  · linarith only [hfull_eq, hlb_val]
  · linarith only [hfull_eq, hub_val']

end ValueFunctionUpperBound

end Papers.arxiv_2511_02518
