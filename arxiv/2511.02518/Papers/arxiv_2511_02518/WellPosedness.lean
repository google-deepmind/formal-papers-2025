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

public import Papers.arxiv_2511_02518.ControlledPayoffIntegrability

/-!
# Passive Strategy and Value-Function Lower Bound (Prop. A.2)

Formalization of the passive no-impulse strategy (`passiveNoImpulseStrategy`), its option-flow
integrability (`isOptionFlowIntegrable_passiveNoImpulseStrategy`), and Proposition A.2
(`\label{PROP:market_making_lower_bound_value_function}`, `main.tex` lines 1790–1835) on
non-oracle `IsControlledMarketSystem` and full admissible domain `-totalLiquidityAsk fA < q` (with
signed initial resilient component `e.d : ℝ` per `e.IsDomainValid`), from Paulin Aubert,
Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, Appendix A.2).

## Main declarations

- **Passive no-impulse strategy & counting helpers**: `passiveNoImpulseStrategy`,
  `isAdmissibleStrategy_passiveNoImpulseStrategy`,
  `isOptionFlowIntegrable_passiveNoImpulseStrategy`, `stoppingSumFrom_le_mul_counting_of_le`,
  `stoppingSumFrom_nonpos_of_le_zero`.
- **Lower bound (Prop. A.2, `main.tex` lines 1790–1835)**:
  `lower_bound_passive_objective`, `lower_bound_value_function`.

## Source correspondence

- `\label{PROP:market_making_lower_bound_value_function}`, `\label{eq:penalty-lb}`,
  `\label{eq:option-lb}`, `\label{eq:PA-ub}` (`main.tex` lines 1790–1835):
  `lower_bound_passive_objective`, `lower_bound_value_function`.

## Formalization notes

See `README.md#formalization-notes` Item 5 regarding `-totalLiquidityAsk fA < q` in
Definition 2.2 (`main.tex` line 411) and Proposition A.2 (`main.tex` lines 1792, 1815).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### 1. Passive No-Impulse Strategy and Counting-Sum Utilities -/

section PassiveStrategy

/-- Passive strategy with constant ask quote `α0`, zero bid quote `β ≡ 0`, and no underlying
interventions (`ν_k = τ_j = ⊤`, `ξ_k^- = ξ_j^+ = 0`), used in the proof of Proposition A.2
(`main.tex` line 1799). -/
def passiveNoImpulseStrategy (Ω : Type*) (α0 : ℝ) : OptionUnderlyingStrategy Ω where
  alpha := fun _ _ ↦ α0
  beta := fun _ _ ↦ 0
  sellTimes := fun _ _ ↦ ⊤
  sellSizes := fun _ _ ↦ 0
  buyTimes := fun _ _ ↦ ⊤
  buySizes := fun _ _ ↦ 0

/-- Evaluation of `alpha` on `passiveNoImpulseStrategy`. -/
@[simp, grind =]
theorem passiveNoImpulseStrategy_alpha (Ω : Type*) (α0 t : ℝ) (ω : Ω) :
    (passiveNoImpulseStrategy Ω α0).alpha t ω = α0 := by rfl

/-- Evaluation of `beta` on `passiveNoImpulseStrategy`. -/
@[simp, grind =]
theorem passiveNoImpulseStrategy_beta (Ω : Type*) (α0 t : ℝ) (ω : Ω) :
    (passiveNoImpulseStrategy Ω α0).beta t ω = 0 := by rfl

/-- Evaluation of `sellTimes` on `passiveNoImpulseStrategy`. -/
@[simp, grind =]
theorem passiveNoImpulseStrategy_sellTimes (Ω : Type*) (α0 : ℝ) (i : ℕ) (ω : Ω) :
    (passiveNoImpulseStrategy Ω α0).sellTimes i ω = ⊤ := by rfl

/-- Evaluation of `sellSizes` on `passiveNoImpulseStrategy`. -/
@[simp, grind =]
theorem passiveNoImpulseStrategy_sellSizes (Ω : Type*) (α0 : ℝ) (i : ℕ) (ω : Ω) :
    (passiveNoImpulseStrategy Ω α0).sellSizes i ω = 0 := by rfl

/-- Evaluation of `buyTimes` on `passiveNoImpulseStrategy`. -/
@[simp, grind =]
theorem passiveNoImpulseStrategy_buyTimes (Ω : Type*) (α0 : ℝ) (j : ℕ) (ω : Ω) :
    (passiveNoImpulseStrategy Ω α0).buyTimes j ω = ⊤ := by rfl

/-- Evaluation of `buySizes` on `passiveNoImpulseStrategy`. -/
@[simp, grind =]
theorem passiveNoImpulseStrategy_buySizes (Ω : Type*) (α0 : ℝ) (j : ℕ) (ω : Ω) :
    (passiveNoImpulseStrategy Ω α0).buySizes j ω = 0 := by rfl

/-- `stoppingCountingProcess` of the infinite time `⊤` vanishes identically. -/
theorem stoppingCountingProcess_top (Ω : Type*) (t : ℝ) (ω : Ω) :
    stoppingCountingProcess (fun (_ : ℕ) (_ : Ω) ↦ (⊤ : WithTop ℝ)) t ω = 0 := by
  simp [stoppingCountingProcess_apply]

/-- `stoppingSumFrom` of the infinite time `⊤` vanishes identically. -/
theorem stoppingSumFrom_top (Ω : Type*) (g : ℕ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    stoppingSumFrom (fun (_ : ℕ) (_ : Ω) ↦ (⊤ : WithTop ℝ)) g t T ω = 0 := by
  simp [stoppingSumFrom_apply]

/-- Under `passiveNoImpulseStrategy`, the underlying inventory stays constant at `q`. -/
theorem underlyingInventoryProcess_passiveNoImpulseStrategy {Ω : Type*} (q α0 t u : ℝ) (ω : Ω) :
    underlyingInventoryProcess q (passiveNoImpulseStrategy Ω α0) t u ω = q := by
  simp [underlyingInventoryProcess_apply]

/-- Under `passiveNoImpulseStrategy`, the underlying impulse cash vanishes. -/
theorem underlyingImpulseCash_passiveNoImpulseStrategy {Ω : Type*} (fB fA : ℝ → ℝ) (c α0 : ℝ)
    (P S : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    underlyingImpulseCash fB fA c P S (passiveNoImpulseStrategy Ω α0) t T ω = 0 := by
  simp [underlyingImpulseCash_apply]

/-- Upper bound `stoppingSumFrom τ g t T ω ≤ B * stoppingCountingProcess τ T ω` requiring only
`0 ≤ B` and `g i ω ≤ B` on active stopping times `τ i ω ∈ [t, T]` (allowing negative `g i ω`). -/
theorem stoppingSumFrom_le_mul_counting_of_le {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    {g : ℕ → Ω → ℝ} (hfin : ∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < τ i ω)
    (t T : ℝ) {ω : Ω} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, (t : WithTop ℝ) ≤ τ i ω → τ i ω ≤ (T : WithTop ℝ) → g i ω ≤ B) :
    stoppingSumFrom τ g t T ω ≤ B * stoppingCountingProcess τ T ω := by
  obtain ⟨M, hM⟩ := hfin T ω
  rw [stoppingSumFrom_eq_sum_range_of_gt hM, stoppingCountingProcess_eq_sum_range_of_gt hM,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hle : τ i ω ≤ (T : WithTop ℝ)
  · simp only [hle, and_true, ↓reduceIte, mul_one]
    split_ifs with hge
    · exact hg i hge hle
    · exact hB
  · simp [hle]

/-- Non-positivity `stoppingSumFrom τ g t T ω ≤ 0` when active summands satisfy `g i ω ≤ 0`. -/
theorem stoppingSumFrom_nonpos_of_le_zero {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    {g : ℕ → Ω → ℝ} (hfin : ∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < τ i ω)
    (t T : ℝ) {ω : Ω}
    (hg : ∀ i, (t : WithTop ℝ) ≤ τ i ω → τ i ω ≤ (T : WithTop ℝ) → g i ω ≤ 0) :
    stoppingSumFrom τ g t T ω ≤ 0 := by
  simpa using stoppingSumFrom_le_mul_counting_of_le hfin t T (B := 0) le_rfl hg

private lemma isStoppingTime_const_withTop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ mΩ) (c : WithTop ℝ) :
    IsStoppingTime ℱ (fun _ : Ω ↦ c) := by
  intro t
  by_cases h : c ≤ (t : WithTop ℝ)
  · convert @MeasurableSet.univ Ω (ℱ t) using 1; ext ω; simp [h]
  · convert @MeasurableSet.empty Ω (ℱ t) using 1; ext ω; simp [h]

/-- `passiveNoImpulseStrategy Ω α0` is admissible (`IsAdmissibleStrategy`) whenever `0 ≤ α0`,
`0 ≤ cumLiquidityBid fB (bestBid p s)`, `-totalLiquidityAsk fA < q`, and
`0 ≤ totalLiquidityAsk fA`. -/
theorem isAdmissibleStrategy_passiveNoImpulseStrategy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ mΩ) (μ : Measure Ω)
    {fB fA : ℝ → ℝ} {T p s q α0 : ℝ} (hα0 : 0 ≤ α0)
    (hcumB : 0 ≤ cumLiquidityBid fB (bestBid p s))
    (hq_gt : -totalLiquidityAsk fA < q) (htotA : 0 ≤ totalLiquidityAsk fA) :
    IsAdmissibleStrategy ℱ μ fB fA T p s q (passiveNoImpulseStrategy Ω α0) := by
  rw [isAdmissibleStrategy_iff]
  have hpred_const (r : ℝ) :
      (filtrationNNReal ℱ).IsPredictable (fun (_ : ℝ≥0) (_ : Ω) ↦ r) :=
    @measurable_const ℝ (ℝ≥0 × Ω) _ (filtrationNNReal ℱ).predictable r
  have hst_top : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ)) :=
    isStoppingTime_const_withTop ℱ ⊤
  have h0_fn : (fun ω : Ω ↦ stoppingCountingProcess (passiveNoImpulseStrategy Ω α0).sellTimes T ω) =
      0 := funext fun ω ↦ by simp
  have h0_fnB : (fun ω : Ω ↦ stoppingCountingProcess (passiveNoImpulseStrategy Ω α0).buyTimes T ω) =
      0 := funext fun ω ↦ by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [passiveNoImpulseStrategy] using hpred_const α0
  · simpa [passiveNoImpulseStrategy] using hpred_const 0
  · intro t _ ω
    simp [isAdmissibleQuotePair_iff, hα0]
  · intro i
    refine ⟨by simpa [passiveNoImpulseStrategy] using hst_top, ?_⟩
    exact @measurable_const ℝ Ω _ _ 0
  · intro j
    refine ⟨by simpa [passiveNoImpulseStrategy] using hst_top, ?_⟩
    exact @measurable_const ℝ Ω _ _ 0
  · intro i ω; simp [passiveNoImpulseStrategy]
  · intro (u : ℝ) ω
    refine ⟨0, fun i _ ↦ ?_⟩
    rw [passiveNoImpulseStrategy_sellTimes]
    exact WithTop.coe_lt_top u
  · intro j ω; simp [passiveNoImpulseStrategy]
  · intro (u : ℝ) ω
    refine ⟨0, fun j _ ↦ ?_⟩
    rw [passiveNoImpulseStrategy_buyTimes]
    exact WithTop.coe_lt_top u
  · intro i ω
    simp only [passiveNoImpulseStrategy_sellSizes, sub_zero]
    exact ⟨le_rfl, hcumB, hq_gt⟩
  · intro j ω; simp only [passiveNoImpulseStrategy_buySizes]; exact ⟨le_rfl, htotA⟩
  · rw [h0_fn]; exact integrable_zero Ω ℝ μ
  · rw [h0_fn]; exact MemLp.zero
  · rw [h0_fnB]; exact integrable_zero Ω ℝ μ
  · rw [h0_fnB]; exact MemLp.zero

/-- Derived `IsOptionFlowIntegrable` for `passiveNoImpulseStrategy Ω α0` (`α0 ≥ 0`) on any
`IsControlledMarketSystem` under Assumption 2.5 (`IsAdmissibleOptionIntensities`). -/
theorem isOptionFlowIntegrable_passiveNoImpulseStrategy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q α0 : ℝ} {i : ℤ}
    {e : MarketState}
    {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ}
    (ht : t ∈ Icc 0 T) (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus) (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α0)
    (hq_gt : -totalLiquidityAsk fA < q)
    {lamBBar lamABar Clam : ℝ} {b : ℝ → MarketState → ℝ}
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hsys : IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
      θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
      P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
      (passiveNoImpulseStrategy Ω α0)) :
    IsOptionFlowIntegrable μ lamB lamA
      (marketStateProcess (P (passiveNoImpulseStrategy Ω α0))
        (D (passiveNoImpulseStrategy Ω α0)) (S (passiveNoImpulseStrategy Ω α0))
        (lamMinus (passiveNoImpulseStrategy Ω α0)) (lamPlus (passiveNoImpulseStrategy Ω α0)))
      (passiveNoImpulseStrategy Ω α0) t T := by
  let γ0 := passiveNoImpulseStrategy Ω α0
  let E0 := marketStateProcess (P γ0) (D γ0) (S γ0) (lamMinus γ0) (lamPlus γ0)
  have hbook := hsys.state_traj.hbook
  have hcumB := cumLiquidityBid_nonneg hbook.integrable (bestBid e.p e.s)
  have htotA := totalLiquidityAsk_nonneg hbook.integrable
  have hadm0 : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ0 :=
    isAdmissibleStrategy_passiveNoImpulseStrategy ℱ μ hα0 hcumB hq_gt htotA
  have h0S : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ0.sellTimes s) μ := fun s _ ↦ by
    have heq : stoppingCountingProcess γ0.sellTimes s = 0 := funext fun ω ↦ by simp [γ0]
    rw [heq]; exact integrable_zero Ω ℝ μ
  have h0B : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ0.buyTimes s) μ := fun s _ ↦ by
    have heq : stoppingCountingProcess γ0.buyTimes s = 0 := funext fun ω ↦ by simp [γ0]
    rw [heq]; exact integrable_zero Ω ℝ μ
  rcases hsys.optIntensity_prod_measurable ht.1 ht.2 hHawkes hμM hμP hadm0 h0S h0B with
    ⟨_, hlamA_prod⟩
  rcases (isAdmissibleOptionIntensities_iff.mp hlam) with ⟨_, hlamA_pos, _, hlam_pt⟩
  have hHawkes' := hHawkes
  rw [isSubcriticalHawkes_iff] at hHawkes'
  rcases hHawkes' with ⟨hthM, hkapM, _, hthP, hkapP, _⟩
  have hflowA_prod : AEStronglyMeasurable
      (uncurry fun u ω ↦ γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω))
      ((volume.restrict (Ioc t T)).prod μ) := by
    have heq : (uncurry fun u ω ↦
          γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) =
        fun z ↦ α0 * uncurry (fun u ω ↦ lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) z := by
      ext ⟨u, ω⟩; simp [γ0]
    rw [heq]; exact hlamA_prod.const_mul α0
  have hflowA_nn : ∀ u ∈ Ioc t T, ∀ ω,
      0 ≤ γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) := fun u hu ω ↦ by
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    have hla_nn := (hlam_pt u hu_mem α0 hα0 0 le_rfl (E0 u ω)
      (hsys.state_domainValid hr hρ hδ hu_mem ω)).2.2.1
    exact mul_nonneg hα0 hla_nn
  have hflowA_slice : ∀ u ∈ Ioc t T,
      Integrable (fun ω ↦ γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) μ ∧
      ∫ ω, γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) ∂μ ≤ α0 * lamABar := by
    intro u hu
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    have hP := (hsys.state_traj.pds_measurable u).1
    have hD := (hsys.state_traj.pds_measurable u).2.1
    have hS := (hsys.state_traj.pds_measurable u).2.2
    have hlam_i := hsys.state_traj.lam_integrable hthM.le hkapM hμM hthP.le hkapP hμP h0S h0B
      hu_mem
    have hargs : AEMeasurable (fun ω ↦ (u, α0, (0 : ℝ), P γ0 u ω, D γ0 u ω, S γ0 u ω,
        lamMinus γ0 u ω, lamPlus γ0 u ω)) μ :=
      aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk
        (hP.aemeasurable.prodMk (hD.aemeasurable.prodMk (hS.aemeasurable.prodMk
          (hlam_i.1.aemeasurable.prodMk hlam_i.2.aemeasurable))))))
    have hm_lamA : AEStronglyMeasurable
        (fun ω ↦ lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) μ := by
      have heq : (fun ω ↦ lamA u α0 0 ⟨P γ0 u ω, D γ0 u ω, S γ0 u ω,
            lamMinus γ0 u ω, lamPlus γ0 u ω⟩) =
          fun ω ↦ lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) := by
        ext ω; simp [γ0, E0, marketStateProcess_apply]
      exact heq ▸ (hsys.lamA_measurable.comp_aemeasurable hargs).aestronglyMeasurable
    have hm_flow : AEStronglyMeasurable
        (fun ω ↦ γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) μ := by
      have heq : (fun ω ↦ α0 * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) =
          fun ω ↦ γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) := by
        ext ω; simp [γ0]
      exact heq ▸ hm_lamA.const_mul α0
    have hpt_le : ∀ ω, γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) ≤
        α0 * lamABar := fun ω ↦ by
      have hla_le := (hlam_pt u hu_mem α0 hα0 0 le_rfl (E0 u ω)
        (hsys.state_domainValid hr hρ hδ hu_mem ω)).2.2.2.1
      simpa [γ0] using mul_le_mul_of_nonneg_left hla_le hα0
    have hint_u : Integrable
        (fun ω ↦ γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) μ := by
      refine (integrable_const (α0 * lamABar)).mono hm_flow (ae_of_all μ fun ω ↦ ?_)
      have hnn := hflowA_nn u hu ω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
        abs_of_nonneg (hnn.trans (hpt_le ω))]
      exact hpt_le ω
    have hint_val : ∫ ω, γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) ∂μ ≤
        α0 * lamABar := by
      calc ∫ ω, γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) ∂μ
          ≤ ∫ _ : Ω, α0 * lamABar ∂μ := integral_mono hint_u (integrable_const _) hpt_le
        _ = α0 * lamABar := by simp
    exact ⟨hint_u, hint_val⟩
  obtain ⟨hIntA, hPathA, _⟩ := integrable_and_expectation_time_integral_le ht.2
    hflowA_prod hflowA_nn hflowA_slice
  have hflowB0 : ∀ ω, (fun u ↦ γ0.beta u ω * lamB u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) = 0 :=
    fun ω ↦ by ext u; simp [γ0]
  have hPathB : ∀ᵐ ω ∂μ, IntegrableOn
      (fun u ↦ γ0.beta u ω * lamB u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) (Ioc t T) :=
    ae_of_all μ fun ω ↦ by rw [hflowB0 ω]; exact integrableOn_zero
  have hIntB : Integrable
      (fun ω ↦ ∫ u in Ioc t T, γ0.beta u ω * lamB u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) μ := by
    have heq : (fun ω ↦ ∫ u in Ioc t T,
        γ0.beta u ω * lamB u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) = 0 := by
      ext ω; rw [hflowB0 ω]; simp
    rw [heq]; exact integrable_zero Ω ℝ μ
  rw [isOptionFlowIntegrable_iff]
  exact ⟨hPathB, hPathA, hIntB, hIntA⟩

end PassiveStrategy

/-! ### 2. Proposition A.2: Global Lower Bound for the Value Function -/

section ValueFunctionLowerBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **Proposition A.2 (Strategy-level lower bound under `passiveNoImpulseStrategy`)**
(`\label{PROP:market_making_lower_bound_value_function}`, `main.tex` lines 1790–1835):
Under Assumptions 2.1–2.6, there exists a constant `C_minus > 0` depending only on `T` and the
model parameters such that for every `(t, q, i, e) ∈ [0, T] × ℝ × ℤ × ℝ⁵` with
`e.IsDomainValid`, `-Φ_A(+∞) < q` (full admissible domain, including `q > Φ_A(+∞)`), and
every `α0 ≥ 0`, the passive no-impulse strategy `γ₀ = passiveNoImpulseStrategy Ω α0` satisfies
`reducedObjective ... γ₀ t T ≥ -C_minus * (1 + q² + i² + e.sqNorm)`. -/
theorem lower_bound_passive_objective
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c T lamBBar lamABar Clam Cφ Cg Ch : ℝ}
    (hT : 0 ≤ T)
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ)
    (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch) :
    ∃ C_minus : ℝ, 0 < C_minus ∧
      ∀ {t q α0 : ℝ} {i : ℤ} {e : MarketState}
        {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ},
        t ∈ Icc 0 T → 0 ≤ α0 → -totalLiquidityAsk fA < q →
        IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
          (passiveNoImpulseStrategy Ω α0) →
        -C_minus * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) ≤
          reducedObjective μ fB fA φ lamB lamA g h c q i P S
            (fun γ ↦ marketStateProcess (P γ) (D γ) (S γ) (lamMinus γ) (lamPlus γ))
            Nb Na (passiveNoImpulseStrategy Ω α0) t T := by
  have hUA_pos : 0 < UA := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).2.1
  have hUstar : 0 < max UA UB := lt_of_lt_of_le hUA_pos (le_max_left _ _)
  rcases (isAdmissibleOptionIntensities_iff.mp hlam) with ⟨hlamB_pos, hlamA_pos, _, hlam_pt⟩
  obtain ⟨_, C2_I, _, hC2I_pos, hInv⟩ := optionInventory_moments (ℱ := ℱ) (μ := μ)
    hT hlamB_pos hlamA_pos
  obtain ⟨C1_E0, hC1E0_pos, hState1⟩ := state_moment_bounds_first (ℱ := ℱ) (μ := μ)
    hT hUstar hHawkes hμM hμP hr hρ hδ hη le_rfl
  obtain ⟨C2_E0, hC2E0_pos, hState2⟩ := state_moment_bounds_second (ℱ := ℱ) (μ := μ)
    hT hUstar hHawkes hμM hμP hr hρ hδ hη le_rfl le_rfl
  have hCg_pos := (isQuadraticGrowthPenalty_iff.mp hg).1
  have hCh_pos := (isQuadraticGrowthPenalty_iff.mp hh).1
  have hCφ_pos := (isLinearGrowthPayoff_iff.mp hφ).1
  let C_pen := (Cg + Ch) * T * (1 + C2_I + C2_E0)
  let C_opt := Cφ * (1 / 2 + C2_I + (1 / 2) * C2_E0)
  let C_ask := 4 * C1_E0 + UA
  let C_minus := 1 + C_pen + C_opt + C_ask
  have hCm_pos : 0 < C_minus := by dsimp only [C_minus, C_pen, C_opt, C_ask]; positivity
  refine ⟨C_minus, hCm_pos, ?_⟩
  intro t q α0 i e P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
    ht hα0 hq_gt hsys
  let γ0 := passiveNoImpulseStrategy Ω α0
  let E0 := marketStateProcess (P γ0) (D γ0) (S γ0) (lamMinus γ0) (lamPlus γ0)
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hcumB := cumLiquidityBid_nonneg hbook.integrable (bestBid e.p e.s)
  have htotA := totalLiquidityAsk_nonneg hbook.integrable
  have hadm0 : IsAdmissibleStrategy ℱ μ fB fA T e.p e.s q γ0 :=
    isAdmissibleStrategy_passiveNoImpulseStrategy ℱ μ hα0 hcumB hq_gt htotA
  have hopt0 : IsOptionFlowIntegrable μ lamB lamA E0 γ0 t T :=
    isOptionFlowIntegrable_passiveNoImpulseStrategy ht hHawkes hμM hμP hr hρ hδ hα0 hq_gt hlam
      hsys
  have hS0_fn (s : ℝ) : stoppingCountingProcess γ0.sellTimes s = 0 :=
    funext fun ω ↦ by simp [γ0]
  have hB0_fn (s : ℝ) : stoppingCountingProcess γ0.buyTimes s = 0 :=
    funext fun ω ↦ by simp [γ0]
  have hH0_mom1 : ∀ s ∈ Icc 0 T,
      Integrable (stoppingCountingProcess γ0.sellTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ0.sellTimes s ω ∂μ ≤ 0 := fun s _ ↦ by
    rw [hS0_fn s, Pi.zero_def, integral_zero]
    exact ⟨integrable_zero Ω ℝ μ, le_rfl⟩
  have hH0_mom1P : ∀ s ∈ Icc 0 T,
      Integrable (stoppingCountingProcess γ0.buyTimes s) μ ∧
      ∫ ω, stoppingCountingProcess γ0.buyTimes s ω ∂μ ≤ 0 := fun s _ ↦ by
    rw [hB0_fn s, Pi.zero_def, integral_zero]
    exact ⟨integrable_zero Ω ℝ μ, le_rfl⟩
  have hH0_mom2 : ∀ s ∈ Icc 0 T,
      MemLp (stoppingCountingProcess γ0.sellTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ0.sellTimes s ω) ^ 2 ∂μ ≤ 0 := fun s _ ↦ by
    rw [hS0_fn s]
    refine ⟨MemLp.zero, ?_⟩
    have hz : (fun ω : Ω ↦ ((0 : Ω → ℝ) ω) ^ 2) = 0 := funext fun _ ↦ by simp
    rw [hz, Pi.zero_def, integral_zero]
  have hH0_mom2P : ∀ s ∈ Icc 0 T,
      MemLp (stoppingCountingProcess γ0.buyTimes s) 2 μ ∧
      ∫ ω, (stoppingCountingProcess γ0.buyTimes s ω) ^ 2 ∂μ ≤ 0 := fun s _ ↦ by
    rw [hB0_fn s]
    refine ⟨MemLp.zero, ?_⟩
    have hz : (fun ω : Ω ↦ ((0 : Ω → ℝ) ω) ^ 2) = 0 := funext fun _ ↦ by simp
    rw [hz, Pi.zero_def, integral_zero]
  have hrb_le : ∀ s ∈ Icc 0 T, ∀ ω,
      lamB s (γ0.alpha s ω) (γ0.beta s ω) (E0 s ω) ≤ lamBBar := fun s hs ω ↦
    (hlam_pt s hs _ hα0 0 le_rfl (E0 s ω) (hsys.state_domainValid hr hρ hδ hs ω)).2.1
  have hra_le : ∀ s ∈ Icc 0 T, ∀ ω,
      lamA s (γ0.alpha s ω) (γ0.beta s ω) (E0 s ω) ≤ lamABar := fun s hs ω ↦
    (hlam_pt s hs _ hα0 0 le_rfl (E0 s ω) (hsys.state_domainValid hr hρ hδ hs ω)).2.2.2.1
  -- 1. Order-flow drift on [t, T] is nonnegative
  have hflow_nn : ∀ ω, 0 ≤ ∫ u in Ioc t T,
      (γ0.alpha u ω * lamA u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω) -
        γ0.beta u ω * lamB u (γ0.alpha u ω) (γ0.beta u ω) (E0 u ω)) := by
    intro ω
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    have hla_nn := (hlam_pt u hu_mem α0 hα0 0 le_rfl (E0 u ω)
      (hsys.state_domainValid hr hρ hδ hu_mem ω)).2.2.1
    simp only [γ0, passiveNoImpulseStrategy_alpha, passiveNoImpulseStrategy_beta, zero_mul,
      sub_zero]
    exact mul_nonneg hα0 hla_nn
  -- 2. Penalty bound on [t, T]
  let domPen : ℝ → Ω → ℝ := fun u ω ↦
    (Cg + Ch) * (1 + q ^ 2 + (optionInventoryProcess i (Nb γ0) (Na γ0) t u ω) ^ 2 +
      (E0 u ω).sqNorm)
  have hdomPen_meas : AEStronglyMeasurable (uncurry domPen)
      ((volume.restrict (Ioc t T)).prod μ) := by
    rcases hsys.joint_measurable ht.1 ht.2 hHawkes hμM hμP
      (fun s hs ↦ (hH0_mom1 s hs).1) (fun s hs ↦ (hH0_mom1P s hs).1) with
      ⟨_, hE2_m, _, _, _, _, _, hI2_m⟩
    exact (((aestronglyMeasurable_const.add hI2_m).add hE2_m).const_mul (Cg + Ch))
  have hdomPen_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ domPen u ω := fun u _ ω ↦ by
    dsimp only [domPen]
    have := (E0 u ω).sqNorm_nonneg
    positivity
  let Q_norm : ℝ := 1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm
  have hQ_nn : 0 ≤ Q_norm := by
    have := e.sqNorm_nonneg; dsimp only [Q_norm]; positivity
  let K_pen : ℝ := (Cg + Ch) * ((1 + C2_I + C2_E0) * Q_norm)
  have hKpen_nn : 0 ≤ K_pen := by dsimp only [K_pen]; positivity
  have hdomPen_slice : ∀ u ∈ Ioc t T, Integrable (domPen u) μ ∧ ∫ ω, domPen u ω ∂μ ≤ K_pen := by
    intro u hu
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    obtain ⟨_, hIu_L2, _, hIu_sq⟩ := hInv i ht.1 hu.1.le hu.2 hsys.int_opt_bid hsys.int_opt_ask
      hsys.orderly_opt_bid hsys.pos_opt_bid hsys.count_opt_bid
      hsys.orderly_opt_ask hsys.pos_opt_ask hsys.count_opt_ask hrb_le hra_le
    obtain ⟨hEu_int, _, _, _, hEu_sq⟩ := hState2 hu_mem hsys.state_traj
      hH0_mom1 hH0_mom1P hH0_mom2 hH0_mom2P
    have hint_u : Integrable (domPen u) μ :=
      (((integrable_const (1 + q ^ 2)).add hIu_L2.integrable_sq).add hEu_int).const_mul (Cg + Ch)
    have hIu_sq' : ∫ ω, (optionInventoryProcess i (Nb γ0) (Na γ0) t u ω) ^ 2 ∂μ ≤
        C2_I * (1 + (i : ℝ) ^ 2) := by simpa only [sq_abs] using hIu_sq
    have hint_val : ∫ ω, domPen u ω ∂μ ≤ K_pen := by
      dsimp only [domPen]
      rw [integral_const_mul,
        integral_add
          (f := fun ω ↦ 1 + q ^ 2 + (optionInventoryProcess i (Nb γ0) (Na γ0) t u ω) ^ 2)
          (g := fun ω ↦ (E0 u ω).sqNorm)
          ((integrable_const _).add hIu_L2.integrable_sq) hEu_int,
        integral_add (f := fun _ ↦ 1 + q ^ 2)
          (g := fun ω ↦ (optionInventoryProcess i (Nb γ0) (Na γ0) t u ω) ^ 2)
          (integrable_const _) hIu_L2.integrable_sq]
      simp only [integral_const, probReal_univ, one_smul]
      have hsum_in : (1 + q ^ 2) + (∫ ω, (optionInventoryProcess i (Nb γ0) (Na γ0) t u ω) ^ 2 ∂μ) +
          (∫ ω, (E0 u ω).sqNorm ∂μ) ≤ (1 + C2_I + C2_E0) * Q_norm := by
        dsimp only [Q_norm]
        have h1 : 0 ≤ C2_I * (q ^ 2 + e.sqNorm) := by
          have := e.sqNorm_nonneg; positivity
        have h2 : 0 ≤ C2_E0 * (q ^ 2 + (i : ℝ) ^ 2) := by positivity
        have h3 : 0 ≤ (i : ℝ) ^ 2 + e.sqNorm := by
          have := e.sqNorm_nonneg; positivity
        linarith only [hIu_sq', hEu_sq, h1, h2, h3]
      exact mul_le_mul_of_nonneg_left hsum_in (by positivity)
    exact ⟨hint_u, hint_val⟩
  obtain ⟨hdomPen_int, hdomPen_ae_on, hdomPen_E⟩ :=
    integrable_and_expectation_time_integral_le ht.2 hdomPen_meas hdomPen_nn hdomPen_slice
  have hpen_ae_int := (hsys.penalty_integrable ht hHawkes hμM hμP hr hρ hδ hlam hg hh hadm0
    le_rfl le_rfl hH0_mom1 hH0_mom1P hH0_mom2 hH0_mom2P).2
  have hpen_ae : ∀ᵐ ω ∂μ, ∫ u in Ioc t T,
      (g u (underlyingInventoryProcess q γ0 t u ω) (optionInventoryInt i (Nb γ0) (Na γ0) t u ω)
        (E0 u ω) +
       h u (underlyingInventoryProcess q γ0 t u ω) (optionInventoryInt i (Nb γ0) (Na γ0) t u ω)
        (E0 u ω)) ≤ ∫ u in Ioc t T, domPen u ω := by
    filter_upwards [hdomPen_ae_on, hpen_ae_int] with ω hdom_on hpen_on
    refine setIntegral_mono_on hpen_on hdom_on measurableSet_Ioc fun u hu ↦ ?_
    have hu_mem : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    have hgh := ((hg.add hh) |> isQuadraticGrowthPenalty_iff.mp |>.2 u hu_mem
      (underlyingInventoryProcess q γ0 t u ω) (optionInventoryInt i (Nb γ0) (Na γ0) t u ω)
      (E0 u ω)).2
    have hQ_eq : underlyingInventoryProcess q γ0 t u ω = q :=
      underlyingInventoryProcess_passiveNoImpulseStrategy q α0 t u ω
    have hI_eq : (optionInventoryInt i (Nb γ0) (Na γ0) t u ω : ℝ) =
        optionInventoryProcess i (Nb γ0) (Na γ0) t u ω :=
      optionInventoryInt_coe_eq_of_orderly ht.1 hu.1.le hsys.orderly_opt_bid hsys.count_opt_bid
        hsys.orderly_opt_ask hsys.count_opt_ask i ω
    dsimp only [domPen]
    rw [hQ_eq, hI_eq] at hgh
    rwa [hQ_eq]
  have hpen_E_le : ∫ ω, (∫ u in Ioc t T, domPen u ω) ∂μ ≤ C_pen * Q_norm := by
    have hT_sub : (T - t) * K_pen ≤ T * K_pen :=
      mul_le_mul_of_nonneg_right (by linarith only [ht.1]) hKpen_nn
    have hK_eq : T * K_pen = C_pen * Q_norm := by dsimp only [K_pen, C_pen]; ring
    linarith only [hdomPen_E, hT_sub, hK_eq]
  -- 3. Terminal option payoff and ask liquidation cost at T
  obtain ⟨_, hIT_L2, _, hIT_sq⟩ := hInv i ht.1 ht.2 le_rfl hsys.int_opt_bid hsys.int_opt_ask
    hsys.orderly_opt_bid hsys.pos_opt_bid hsys.count_opt_bid
    hsys.orderly_opt_ask hsys.pos_opt_ask hsys.count_opt_ask hrb_le hra_le
  obtain ⟨hET_sq_int, hPT_L2, _, _, hET_sq⟩ := hState2 hT_mem hsys.state_traj
    hH0_mom1 hH0_mom1P hH0_mom2 hH0_mom2P
  obtain ⟨hET_l1_int, hET_l1⟩ := hState1 hT_mem hsys.state_traj hH0_mom1 hH0_mom1P
  have hIT_coe_eq : ∀ ω, (optionInventoryInt i (Nb γ0) (Na γ0) t T ω : ℝ) =
      optionInventoryProcess i (Nb γ0) (Na γ0) t T ω :=
    optionInventoryInt_coe_eq_of_orderly ht.1 ht.2 hsys.orderly_opt_bid hsys.count_opt_bid
      hsys.orderly_opt_ask hsys.count_opt_ask i
  have hopt_info : Integrable (fun ω ↦ Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
      |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|)) μ ∧
      ∫ ω, Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
        |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|) ∂μ ≤ C_opt * Q_norm := by
    have h1 := option_payoff_L1_and_abs_bound hφ hIT_L2 hPT_L2
    refine ⟨h1.1, h1.2.trans ?_⟩
    have hIT_sq' : ∫ ω, (optionInventoryProcess i (Nb γ0) (Na γ0) t T ω) ^ 2 ∂μ ≤
        C2_I * (1 + (i : ℝ) ^ 2) := by simpa only [sq_abs] using hIT_sq
    have hPT_le_E : ∫ ω, (P γ0 T ω) ^ 2 ∂μ ≤ C2_E0 * (1 + e.sqNorm) := by
      refine (integral_mono hPT_L2.integrable_sq hET_sq_int fun ω ↦ ?_).trans hET_sq
      simp only [marketStateProcess_apply, MarketState.sqNorm_apply]
      linarith only [sq_nonneg (D γ0 T ω), sq_nonneg (S γ0 T ω),
        sq_nonneg (lamMinus γ0 T ω), sq_nonneg (lamPlus γ0 T ω)]
    dsimp only [C_opt, Q_norm]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCφ_pos.le
    have hn1 : 0 ≤ (1 / 2 : ℝ) * (q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) := by
      have := e.sqNorm_nonneg; positivity
    have hn2 : 0 ≤ C2_I * (q ^ 2 + e.sqNorm) := by
      have := e.sqNorm_nonneg; positivity
    have hn3 : 0 ≤ (1 / 2) * C2_E0 * (q ^ 2 + (i : ℝ) ^ 2) := by positivity
    linarith only [hIT_sq', hPT_le_E, hn1, hn2, hn3]
  -- Ask cost bound: works for ALL -Φ_A(+∞) < q (including q > Φ_A(+∞) via execRevenueBid ≥ 0)
  let domAsk : Ω → ℝ := fun ω ↦ ((E0 T ω).l1Norm + UA) * |q|
  have hdomAsk_int : Integrable domAsk μ :=
    (hET_l1_int.add (integrable_const UA)).mul_const |q|
  have hdomAsk_E : ∫ ω, domAsk ω ∂μ ≤ C_ask * Q_norm := by
    dsimp only [domAsk]
    rw [integral_mul_const, integral_add hET_l1_int (integrable_const UA), integral_const,
      probReal_univ, one_smul]
    have h1 : ((∫ ω, (E0 T ω).l1Norm ∂μ) + UA) * |q| ≤
        (C1_E0 * (1 + e.l1Norm) + UA) * |q| :=
      mul_le_mul_of_nonneg_right (by linarith only [hET_l1]) (abs_nonneg q)
    have h2 : (C1_E0 * (1 + e.l1Norm) + UA) * |q| ≤ C_ask * Q_norm := by
      have h_young1 : |q| ≤ Q_norm := by
        dsimp only [Q_norm]
        have hsqq : |q| ≤ 1 + q ^ 2 := by
          have hsq := sq_nonneg (|q| - 1)
          have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
          nlinarith only [hsq, hq2]
        have := e.sqNorm_nonneg
        linarith only [hsqq, sq_nonneg (i : ℝ), this]
      have h_young2 : e.l1Norm * |q| ≤ 3 * Q_norm := by
        have hsq5 := e.sq_l1Norm_le_five_mul_sqNorm
        have hsq2 := sq_nonneg (e.l1Norm - 2 * |q|)
        have hqabs : |q| ^ 2 = q ^ 2 := sq_abs q
        have h4 : 4 * (e.l1Norm * |q|) ≤ 5 * e.sqNorm + 4 * q ^ 2 := by
          nlinarith only [hsq2, hqabs, hsq5]
        dsimp only [Q_norm]
        have he_nn := e.sqNorm_nonneg
        linarith only [h4, sq_nonneg (i : ℝ), he_nn, sq_nonneg q]
      have hcomb_q : (1 + e.l1Norm) * |q| ≤ 4 * Q_norm := by
        have hexp : (1 + e.l1Norm) * |q| = |q| + e.l1Norm * |q| := by ring
        linarith only [hexp, h_young1, h_young2]
      have hmul1 : C1_E0 * ((1 + e.l1Norm) * |q|) ≤ C1_E0 * (4 * Q_norm) :=
        mul_le_mul_of_nonneg_left hcomb_q hC1E0_pos.le
      have hmul2 : UA * |q| ≤ UA * Q_norm :=
        mul_le_mul_of_nonneg_left h_young1 hUA_pos.le
      dsimp only [C_ask]
      have hexp2 : (C1_E0 * (1 + e.l1Norm) + UA) * |q| =
          C1_E0 * ((1 + e.l1Norm) * |q|) + UA * |q| := by ring
      linarith only [hexp2, hmul1, hmul2]
    exact h1.trans h2
  -- Combine into a.e. lower bound on reducedPathPayoff
  let lbFun : Ω → ℝ := fun ω ↦
    -(∫ u in Ioc t T, domPen u ω) -
      Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
        |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|) -
      domAsk ω
  have hlb_int : Integrable lbFun μ :=
    (hdomPen_int.neg.sub hopt_info.1).sub hdomAsk_int
  have hlb_ae : lbFun ≤ᵐ[μ] fun ω ↦
      reducedPathPayoff fB fA φ lamB lamA g h c q i (P γ0) (S γ0) E0 (Nb γ0) (Na γ0) γ0 t T ω := by
    filter_upwards [hpen_ae] with ω hpen_w
    dsimp only [lbFun, domAsk]
    rw [reducedPathPayoff_apply]
    have himp0 : underlyingImpulseCash fB fA c (P γ0) (S γ0) γ0 t T ω = 0 :=
      underlyingImpulseCash_passiveNoImpulseStrategy fB fA c α0 (P γ0) (S γ0) t T ω
    have hQT : underlyingInventoryProcess q γ0 t T ω = q :=
      underlyingInventoryProcess_passiveNoImpulseStrategy q α0 t T ω
    rcases hsys.quotes_nonneg hr.le hρ.le hδ hT_mem ω with ⟨hbT_nn, haT_nn⟩
    have hliq_ge := liquidationValue_ge_sub_execCostAsk_of_nonneg_quotes φ hbook.integrable q
      (optionInventoryInt i (Nb γ0) (Na γ0) t T ω) hbT_nn haT_nn
    have hopt_ge : -Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
        |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|) ≤
        (optionInventoryInt i (Nb γ0) (Na γ0) t T ω : ℝ) * φ (P γ0 T ω) := by
      have habs := mul_payoff_abs_le hφ (optionInventoryInt i (Nb γ0) (Na γ0) t T ω) (P γ0 T ω)
      rw [hIT_coe_eq ω] at habs ⊢
      have hneg := neg_le_of_abs_le habs
      linarith only [hneg]
    have hask_le : execCostAsk fA (bestAsk (P γ0 T ω) (S γ0 T ω)) |q| ≤
        ((E0 T ω).l1Norm + UA) * |q| := by
      rcases le_or_gt 0 q with hq0 | hq0
      · have hcost_add := execCostAsk_le_add_mul_of_nonneg hbook haT_nn (abs_nonneg q)
        have ha_le : bestAsk (P γ0 T ω) (S γ0 T ω) ≤ (E0 T ω).l1Norm := by
          have hdom := MarketState.isDomainValid_iff.mp (hsys.state_domainValid hr hρ hδ hT_mem ω)
          have hp_nn : 0 ≤ P γ0 T ω := by
            simpa only [marketStateProcess_apply] using hdom.1
          have hs_nn : 0 ≤ S γ0 T ω := by
            simpa only [marketStateProcess_apply] using hdom.2.1
          simp only [bestAsk_apply, E0, marketStateProcess_apply, MarketState.l1Norm_apply]
          rw [abs_of_nonneg hp_nn, abs_of_nonneg hs_nn]
          linarith [abs_nonneg (D γ0 T ω), abs_nonneg (lamMinus γ0 T ω),
            abs_nonneg (lamPlus γ0 T ω)]
        exact hcost_add.trans (mul_le_mul_of_nonneg_right (by linarith only [ha_le]) (abs_nonneg q))
      · have hq_abs_le : |q| ≤ totalLiquidityAsk fA := by
          rw [abs_of_neg hq0]; linarith only [hq_gt]
        have hcost_add := execCostAsk_le_add_mul hbook (abs_nonneg q) hq_abs_le
          (a := bestAsk (P γ0 T ω) (S γ0 T ω))
        have ha_le : bestAsk (P γ0 T ω) (S γ0 T ω) ≤ (E0 T ω).l1Norm := by
          have hdom := MarketState.isDomainValid_iff.mp (hsys.state_domainValid hr hρ hδ hT_mem ω)
          have hp_nn : 0 ≤ P γ0 T ω := by
            simpa only [marketStateProcess_apply] using hdom.1
          have hs_nn : 0 ≤ S γ0 T ω := by
            simpa only [marketStateProcess_apply] using hdom.2.1
          simp only [bestAsk_apply, E0, marketStateProcess_apply, MarketState.l1Norm_apply]
          rw [abs_of_nonneg hp_nn, abs_of_nonneg hs_nn]
          linarith [abs_nonneg (D γ0 T ω), abs_nonneg (lamMinus γ0 T ω),
            abs_nonneg (lamPlus γ0 T ω)]
        exact hcost_add.trans (mul_le_mul_of_nonneg_right (by linarith only [ha_le]) (abs_nonneg q))
    rw [himp0, hQT]
    have hflow_w := hflow_nn ω
    linarith only [hflow_w, hpen_w, hliq_ge, hopt_ge, hask_le]
  have hpay_int := hsys.payoff_integrable ht hHawkes hμM hμP hr hρ hδ hlam hφ hg hh hadm0 hopt0
    le_rfl le_rfl hH0_mom1 hH0_mom1P hH0_mom2 hH0_mom2P
  rw [reducedObjective_apply]
  have hint_mono := integral_mono_ae hlb_int hpay_int hlb_ae
  have hlb_eval : ∫ ω, lbFun ω ∂μ =
      -(∫ ω, (∫ u in Ioc t T, domPen u ω) ∂μ) -
      (∫ ω, Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
        |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|) ∂μ) -
      (∫ ω, domAsk ω ∂μ) := by
    dsimp only [lbFun]
    rw [integral_sub
        (f := fun ω ↦ -(∫ u in Ioc t T, domPen u ω) -
          Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
            |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|))
        (g := domAsk)
        (hdomPen_int.neg.sub hopt_info.1) hdomAsk_int,
      integral_sub (f := fun ω ↦ -(∫ u in Ioc t T, domPen u ω))
        (g := fun ω ↦ Cφ * (|optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| +
          |optionInventoryProcess i (Nb γ0) (Na γ0) t T ω| * |P γ0 T ω|))
        hdomPen_int.neg hopt_info.1,
      integral_neg]
  have hCm_le : -C_minus * Q_norm ≤ -(C_pen * Q_norm) - C_opt * Q_norm - C_ask * Q_norm := by
    dsimp only [C_minus]; nlinarith only [hQ_nn]
  linarith only [hint_mono, hlb_eval, hpen_E_le, hopt_info.2, hdomAsk_E, hCm_le]

/-- **Proposition A.2 (Global lower bound for the value function `v`)**
(`\label{PROP:market_making_lower_bound_value_function}`, `main.tex` lines 1790–1835):
Whenever `passiveNoImpulseStrategy Ω α0 ∈ 𝒜` (`α0 ≥ 0`, `-Φ_A(+∞) < q`) and the strategy objectives
on `𝒜` are bounded above, `reducedValueFun ... 𝒜 t T ≥ -C_minus * (1 + q² + i² + e.sqNorm)`. -/
theorem lower_bound_value_function
    {fB fA φ : ℝ → ℝ} {lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ}
    {b : ℝ → MarketState → ℝ} {g h : ℝ → ℝ → ℤ → MarketState → ℝ}
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c T lamBBar lamABar Clam Cφ Cg Ch : ℝ}
    (hT : 0 ≤ T)
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (hlam : IsAdmissibleOptionIntensities lamB lamA b T lamBBar lamABar Clam)
    (hφ : IsLinearGrowthPayoff φ Cφ)
    (hg : IsQuadraticGrowthPenalty g T Cg)
    (hh : IsQuadraticGrowthPenalty h T Ch) :
    ∃ C_minus : ℝ, 0 < C_minus ∧
      ∀ {t q α0 : ℝ} {i : ℤ} {e : MarketState} {𝒜 : Set (OptionUnderlyingStrategy Ω)}
        {P D S lamMinus lamPlus NMinus NPlus Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ},
        t ∈ Icc 0 T → 0 ≤ α0 → -totalLiquidityAsk fA < q →
        passiveNoImpulseStrategy Ω α0 ∈ 𝒜 →
        BddAbove ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i P S
          (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
          Nb Na γ t T) '' 𝒜) →
        IsControlledMarketSystem ℱ μ fB fA φ lamB lamA g h
          θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η c t T q i e
          P D S lamMinus lamPlus NMinus NPlus Nb Na τMinus τPlus markMinus markPlus τb τa
          (passiveNoImpulseStrategy Ω α0) →
        -C_minus * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) ≤
          reducedValueFun μ fB fA φ lamB lamA g h c q i P S
            (fun γ' ↦ marketStateProcess (P γ') (D γ') (S γ') (lamMinus γ') (lamPlus γ'))
            Nb Na 𝒜 t T := by
  obtain ⟨C_minus, hCm_pos, hlb⟩ := lower_bound_passive_objective (ℱ := ℱ) (μ := μ)
    hT hbook hHawkes hμM hμP hr hρ hδ hη hlam hφ hg hh
  refine ⟨C_minus, hCm_pos, ?_⟩
  intro t q α0 i e 𝒜 P D S lamMinus lamPlus NMinus NPlus Nb Na
    τMinus τPlus markMinus markPlus τb τa ht hα0 hq_gt hmem hbdd hsys
  rw [reducedValueFun_apply]
  exact (hlb ht hα0 hq_gt hsys).trans (le_csSup hbdd ⟨passiveNoImpulseStrategy Ω α0, hmem, rfl⟩)

end ValueFunctionLowerBound

end Papers.arxiv_2511_02518
