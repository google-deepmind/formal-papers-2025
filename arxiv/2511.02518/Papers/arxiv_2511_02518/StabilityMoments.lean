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

public import Papers.arxiv_2511_02518.CoupledTrajectory
public import Papers.arxiv_2511_02518.HawkesMoments

/-!
# Stability and Moment Estimates for the Full Controlled Market State (Proposition A.1)

Formalization of Proposition A.1 (`\label{PROP:market_making_state_moment_bounds}`) from Paulin
Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market
impact* (`main.tex`, `arXiv:2511.02518v2`, Appendix A.1).

The trajectory interface `IsControlledStateTrajectory` explicitly ties `(P, D, S)` to the
piecewise-ODE / jump rollout `coupledStateP`, `coupledStateD`, `coupledStateS` solving Equations
(2.6)–(2.8) on `[0, T]` with initial domain-valid state `e.IsDomainValid` (permitting signed
transient component `e.d : ℝ` per `main.tex:282`), derives slicewise intensity integrability via
`integrable_of_linearHawkesSDE` and slicewise/joint product measurability via
`coupledState_measurable`, `coupledState_aestronglyMeasurable_prod`, and
`aestronglyMeasurable_prod_of_rightContinuous`, and proves first- and second-moment stability
bounds `state_moment_bounds_first` and `state_moment_bounds_second`.

## Main declarations

- **Controlled state trajectory interface**: `IsControlledStateTrajectory`, `.lam_integrable`,
  `.pds_measurable`, `.aestronglyMeasurable_lam_prod`, `.aestronglyMeasurable_pds_prod`,
  `.impact_dynamics`, `.pathwise_bounds`.
- **Full 5-dimensional market state moment bounds (Prop. A.1, `main.tex` lines 1671–1784)**:
  `state_moment_bounds_first`, `state_moment_bounds_second`.

## Source correspondence

- `\label{PROP:market_making_state_moment_bounds}`,
  `\label{EQN:market_making_bound_resilient_part}`, `\label{EQN:market_making_bound_spread}`,
  `\label{EQN:market_making_bound_mid_price}` (`main.tex` lines 1671–1784):
  `state_moment_bounds_first`, `state_moment_bounds_second`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section StateMomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  linarith [sq_add_two_le (a + b) (c + d), sq_add_two_le a b, sq_add_two_le c d]

/-- Pathwise and stochastic trajectory hypotheses for the coupled 5-dimensional market state
`E_u = (P_u, D_u, S_u, λ_u^-, λ_u^+)` on `[0, T]` (`main.tex` §§2.1.3 & Prop. A.1):
exogenous Hawkes counting processes `(N^-, N^+)` with jump epochs `(τ^-, τ^+)` and bounded marks
`(mark^-, mark^+)` together with strategy `γ` drive `(P, D, S)` explicitly via
`coupledStateP`, `coupledStateD`, `coupledStateS`. Slicewise intensity integrability and
slicewise/product measurability are derived theorems rather than assumed fields. -/
structure IsControlledStateTrajectory (ℱ : Filtration ℝ mΩ) (μ : Measure Ω)
    (fB fA : ℝ → ℝ)
    (θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ) (e : MarketState)
    (P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ)
    (τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) : Prop where
  /-- Initial domain validity `0 ≤ e.p, e.s, e.lamMinus, e.lamPlus` (allowing signed `e.d : ℝ`). -/
  init_valid : e.IsDomainValid
  /-- Initial spread exceeds minimum spread: `δ ≤ e.s`. -/
  spread_init : δ ≤ e.s
  /-- Order-book admissibility for `(fB, fA)` with depth bounds `(UB, UA)`. -/
  hbook : IsAdmissibleOrderBook fB fA UB UA
  /-- Impact splitting parameter `η ∈ [0, 1]`. -/
  hη : η ∈ Icc 0 1
  /-- Bid-side Hawkes stochastic intensity. -/
  int_minus : IsStochasticIntensity ℱ μ NMinus lamMinus
  /-- Ask-side Hawkes stochastic intensity. -/
  int_plus : IsStochasticIntensity ℱ μ NPlus lamPlus
  /-- Orderly jump epochs on the bid side. -/
  orderly_minus : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τMinus n ω)
  /-- Strictly positive first jump on the bid side. -/
  pos_minus : ∀ ω, 0 < τMinus 0 ω
  /-- Counting representation on the bid side. -/
  count_minus : ∀ s ≥ 0, ∀ ω, NMinus s ω = seqCountingProcess τMinus s ω
  /-- Measurability of bid-side jump times and marks. -/
  meas_minus : ∀ k, Measurable (τMinus k) ∧ Measurable (markMinus k)
  /-- Orderly jump epochs on the ask side. -/
  orderly_plus : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τPlus n ω)
  /-- Strictly positive first jump on the ask side. -/
  pos_plus : ∀ ω, 0 < τPlus 0 ω
  /-- Counting representation on the ask side. -/
  count_plus : ∀ s ≥ 0, ∀ ω, NPlus s ω = seqCountingProcess τPlus s ω
  /-- Measurability of ask-side jump times and marks. -/
  meas_plus : ∀ l, Measurable (τPlus l) ∧ Measurable (markPlus l)
  /-- Strategy sell stopping times and adapted sizes. -/
  hsell_st : ∀ k, ∃ hν : IsStoppingTime ℱ (γ.sellTimes k),
    Measurable[hν.measurableSpace] (γ.sellSizes k)
  /-- Strategy buy stopping times and adapted sizes. -/
  hbuy_st : ∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
    Measurable[hτ.measurableSpace] (γ.buySizes j)
  /-- Positive strategy impulse times (`0 < ν_k, 0 < τ_j`). -/
  strat_pos : (∀ k ω, (0 : WithTop ℝ) < γ.sellTimes k ω) ∧
    (∀ j ω, (0 : WithTop ℝ) < γ.buyTimes j ω)
  /-- Non-accumulation of strategy sell impulses on `[0, T]`. -/
  h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω
  /-- Non-accumulation of strategy buy impulses on `[0, T]`. -/
  h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω
  /-- Right-continuity of exogenous intensity paths `λ^-, λ^+` on `[0, T)`. -/
  lam_rightContinuous : ∀ ω, ∀ u ∈ Ico 0 T,
    ContinuousWithinAt (fun v ↦ lamMinus v ω) (Ici u) u ∧
    ContinuousWithinAt (fun v ↦ lamPlus v ω) (Ici u) u
  /-- Bid-side Hawkes integral SDE on `[0, T]`. -/
  sde_minus : ∀ ω, ∀ s ∈ Icc 0 T, lamMinus s ω = e.lamMinus +
    θMinus * μMinus * s - θMinus * (∫ v in Ioc 0 s, lamMinus v ω) +
    κMinus * NMinus s ω + κMinus * stoppingCountingProcess γ.sellTimes s ω
  /-- Ask-side Hawkes integral SDE on `[0, T]`. -/
  sde_plus : ∀ ω, ∀ s ∈ Icc 0 T, lamPlus s ω = e.lamPlus +
    θPlus * μPlus * s - θPlus * (∫ v in Ioc 0 s, lamPlus v ω) +
    κPlus * NPlus s ω + κPlus * stoppingCountingProcess γ.buyTimes s ω
  /-- Mid-price trajectory equality with the coupled Equations (2.6)–(2.8) rollout. -/
  P_eq : P = coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
    (fun ω ↦ (orderly_minus ω).exists_forall_gt T)
    (fun ω ↦ (orderly_plus ω).exists_forall_gt T) h_stM h_stP
  /-- Transient-impact trajectory equality with the coupled Equations (2.6)–(2.8) rollout. -/
  D_eq : D = coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
    (fun ω ↦ (orderly_minus ω).exists_forall_gt T)
    (fun ω ↦ (orderly_plus ω).exists_forall_gt T) h_stM h_stP
  /-- Spread trajectory equality with the coupled Equations (2.6)–(2.8) rollout. -/
  S_eq : S = coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
    (fun ω ↦ (orderly_minus ω).exists_forall_gt T)
    (fun ω ↦ (orderly_plus ω).exists_forall_gt T) h_stM h_stP

omit [IsProbabilityMeasure μ] in
private lemma isControlled_zero_mono
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    (ω : Ω) :
    stoppingCountingProcess γ.sellTimes 0 ω = 0 ∧
    stoppingCountingProcess γ.buyTimes 0 ω = 0 ∧
    MonotoneOn (fun u ↦ stoppingCountingProcess γ.sellTimes u ω) (Icc 0 T) ∧
    MonotoneOn (fun u ↦ stoppingCountingProcess γ.buyTimes u ω) (Icc 0 T) := by
  have monoOn (τ : ℕ → Ω → WithTop ℝ) (hfin : ∀ ω', ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < τ k ω') :
      MonotoneOn (fun u ↦ stoppingCountingProcess τ u ω) (Icc 0 T) := by
    intro u hu v hv huv
    dsimp only
    obtain ⟨M, hM⟩ := hfin ω
    rw [stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hu.2) (hM k hk),
        stoppingCountingProcess_eq_sum_range_of_gt fun k hk ↦
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hv.2) (hM k hk)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hu' hv'
    · exact le_rfl
    · exact absurd (hu'.trans (WithTop.coe_le_coe.mpr huv)) hv'
    · norm_num
    · exact le_rfl
  exact ⟨stoppingCountingProcess_zero_eq_zero_of_pos fun k ↦ htraj.strat_pos.1 k ω,
    stoppingCountingProcess_zero_eq_zero_of_pos fun j ↦ htraj.strat_pos.2 j ω,
    monoOn γ.sellTimes htraj.h_stM, monoOn γ.buyTimes htraj.h_stP⟩

omit [IsProbabilityMeasure μ] in
/-- Derived slicewise `μ`-integrability of Hawkes intensities `(λ^-, λ^+)` on `[0, T]` via
`integrable_of_linearHawkesSDE`. -/
lemma IsControlledStateTrajectory.lam_integrable [IsFiniteMeasure μ]
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    (hθM : 0 ≤ θMinus) (hκM : 0 ≤ κMinus) (hμM : 0 ≤ μMinus)
    (hθP : 0 ≤ θPlus) (hκP : 0 ≤ κPlus) (hμP : 0 ≤ μPlus)
    (hHM_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ)
    (hHP_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Integrable (lamMinus s) μ ∧ Integrable (lamPlus s) μ := by
  have he := MarketState.isDomainValid_iff.mp htraj.init_valid
  refine ⟨integrable_of_linearHawkesSDE hθM hμM hκM he.2.2.1 hs htraj.int_minus
      (fun ω ↦ stoppingCountingProcess_nonneg γ.sellTimes s ω) (hHM_int s hs)
      (fun ω ↦ htraj.sde_minus ω s hs),
    integrable_of_linearHawkesSDE hθP hμP hκP he.2.2.2 hs htraj.int_plus
      (fun ω ↦ stoppingCountingProcess_nonneg γ.buyTimes s ω) (hHP_int s hs)
      (fun ω ↦ htraj.sde_plus ω s hs)⟩

omit [IsProbabilityMeasure μ] in
/-- Derived slicewise `mΩ`-measurability of `(P u, D u, S u)` from `coupledState_measurable`. -/
lemma IsControlledStateTrajectory.pds_measurable
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    (u : ℝ) :
    Measurable (P u) ∧ Measurable (D u) ∧ Measurable (S u) := by
  have hm := coupledState_measurable (r := r) (ρ := ρ) (δ := δ) (η := η) (T := T)
    htraj.hbook e τMinus τPlus markMinus markPlus γ
    (fun k ↦ (htraj.meas_minus k).1) (fun l ↦ (htraj.meas_plus l).1)
    (fun k ↦ (htraj.meas_minus k).2) (fun l ↦ (htraj.meas_plus l).2)
    htraj.hsell_st htraj.hbuy_st (fun ω ↦ (htraj.orderly_minus ω).exists_forall_gt T)
    (fun ω ↦ (htraj.orderly_plus ω).exists_forall_gt T) htraj.h_stM htraj.h_stP u
  exact ⟨htraj.P_eq ▸ hm.1, htraj.D_eq ▸ hm.2.1, htraj.S_eq ▸ hm.2.2⟩

omit [IsProbabilityMeasure μ] in
/-- Derived joint product `AEStronglyMeasurable` of `(P, D, S)` on
`(volume.restrict (Ioc t T)).prod μ`. -/
lemma IsControlledStateTrajectory.aestronglyMeasurable_pds_prod [SFinite μ]
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    AEStronglyMeasurable (uncurry P) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry D) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry S) ((volume.restrict (Ioc t T)).prod μ) := by
  have hm := coupledState_aestronglyMeasurable_prod (ℱ := ℱ) (μ := μ)
    (r := r) (ρ := ρ) (δ := δ) (η := η) (T := T) ht htT htraj.hbook htraj.hη htraj.spread_init
    τMinus τPlus markMinus markPlus γ htraj.orderly_minus htraj.orderly_plus
    (fun k ↦ (htraj.meas_minus k).1) (fun l ↦ (htraj.meas_plus l).1)
    (fun k ↦ (htraj.meas_minus k).2) (fun l ↦ (htraj.meas_plus l).2)
    htraj.hsell_st htraj.hbuy_st htraj.h_stM htraj.h_stP
  exact ⟨htraj.P_eq ▸ hm.1, htraj.D_eq ▸ hm.2.1, htraj.S_eq ▸ hm.2.2⟩

omit [IsProbabilityMeasure μ] in
/-- Derived joint product `AEStronglyMeasurable` of `(lamMinus, lamPlus)` on
`(volume.restrict (Ioc t T)).prod μ` via `aestronglyMeasurable_prod_of_rightContinuous`. -/
lemma IsControlledStateTrajectory.aestronglyMeasurable_lam_prod [IsFiniteMeasure μ]
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    (hθM : 0 ≤ θMinus) (hκM : 0 ≤ κMinus) (hμM : 0 ≤ μMinus)
    (hθP : 0 ≤ θPlus) (hκP : 0 ≤ κPlus) (hμP : 0 ≤ μPlus)
    (hHM_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ)
    (hHP_int : ∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    AEStronglyMeasurable (uncurry lamMinus) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry lamPlus) ((volume.restrict (Ioc t T)).prod μ) := by
  have hslice : ∀ u ∈ Ioc t T, AEStronglyMeasurable (lamMinus u) μ ∧
      AEStronglyMeasurable (lamPlus u) μ := fun u hu ↦
    let hi := htraj.lam_integrable hθM hκM hμM hθP hκP hμP hHM_int hHP_int ⟨ht.trans hu.1.le, hu.2⟩
    ⟨hi.1.aestronglyMeasurable, hi.2.aestronglyMeasurable⟩
  exact ⟨aestronglyMeasurable_prod_of_rightContinuous htT (fun u hu ↦ (hslice u hu).1)
      (fun ω u hu ↦ (htraj.lam_rightContinuous ω u ⟨ht.trans hu.1, hu.2⟩).1),
    aestronglyMeasurable_prod_of_rightContinuous htT (fun u hu ↦ (hslice u hu).2)
      (fun ω u hu ↦ (htraj.lam_rightContinuous ω u ⟨ht.trans hu.1, hu.2⟩).2)⟩

omit [IsProbabilityMeasure μ] in
/-- Extracted jump-impact dynamics and pathwise integral identities on `[0, T]` from
`coupledState_spec`. -/
lemma IsControlledStateTrajectory.impact_dynamics
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    (ω : Ω) :
    ∃ JPlus JMinus JS JP : ℝ → ℝ,
      JPlus 0 = 0 ∧ JMinus 0 = 0 ∧ JS 0 = 0 ∧
      MonotoneOn JPlus (Icc 0 T) ∧ MonotoneOn JMinus (Icc 0 T) ∧ MonotoneOn JS (Icc 0 T) ∧
      (∀ u ∈ Icc 0 T, IntegrableOn (fun v ↦ D v ω) (Ioc 0 u) ∧
        IntegrableOn (fun v ↦ S v ω) (Ioc 0 u)) ∧
      (∀ u ∈ Icc 0 T, JPlus u + JMinus u ≤ ((1 - η) / 2) * max UA UB *
        (NPlus u ω + NMinus u ω + stoppingCountingProcess γ.buyTimes u ω +
          stoppingCountingProcess γ.sellTimes u ω)) ∧
      (∀ u ∈ Icc 0 T, JS u ≤ max UA UB *
        (NPlus u ω + NMinus u ω + stoppingCountingProcess γ.buyTimes u ω +
          stoppingCountingProcess γ.sellTimes u ω)) ∧
      (∀ u ∈ Icc 0 T, |JP u| ≤ (η / 2) * max UA UB *
        (NPlus u ω + NMinus u ω + stoppingCountingProcess γ.buyTimes u ω +
          stoppingCountingProcess γ.sellTimes u ω)) ∧
      (∀ s ∈ Icc 0 T, D s ω = e.d - r * (∫ v in Ioc 0 s, D v ω) + (JPlus s - JMinus s)) ∧
      (∀ s ∈ Icc 0 T, S s ω = e.s - ρ * (∫ v in Ioc 0 s, (S v ω - δ)) + JS s) ∧
      (∀ u ∈ Icc 0 T, P u ω = e.p - e.d + D u ω + JP u) := by
  have hspec := (coupledState_spec (r := r) (ρ := ρ) (markMinus := markMinus) (markPlus := markPlus)
    htraj.hbook htraj.hη htraj.spread_init htraj.orderly_minus htraj.orderly_plus
    htraj.h_stM htraj.h_stP).2.2 ω
  rcases hspec with
    ⟨hjp0, hjm0, hjs0, hjpm, hjmm, hjsm, hDSi, hjpm_b, hjs_b, hjp_b, hD_sol, hS_sol, hP_sol, _⟩
  have hP_u (u : ℝ) : P u ω = coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω' ↦ (htraj.orderly_minus ω').exists_forall_gt T)
      (fun ω' ↦ (htraj.orderly_plus ω').exists_forall_gt T) htraj.h_stM htraj.h_stP u ω :=
    congrFun (congrFun htraj.P_eq u) ω
  have hD_u (u : ℝ) : D u ω = coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω' ↦ (htraj.orderly_minus ω').exists_forall_gt T)
      (fun ω' ↦ (htraj.orderly_plus ω').exists_forall_gt T) htraj.h_stM htraj.h_stP u ω :=
    congrFun (congrFun htraj.D_eq u) ω
  have hS_u (u : ℝ) : S u ω = coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω' ↦ (htraj.orderly_minus ω').exists_forall_gt T)
      (fun ω' ↦ (htraj.orderly_plus ω').exists_forall_gt T) htraj.h_stM htraj.h_stP u ω :=
    congrFun (congrFun htraj.S_eq u) ω
  refine ⟨fun u ↦ coupledStateJPlus fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω ↦ (htraj.orderly_minus ω).exists_forall_gt T)
      (fun ω ↦ (htraj.orderly_plus ω).exists_forall_gt T) htraj.h_stM htraj.h_stP u ω,
    fun u ↦ coupledStateJMinus fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω ↦ (htraj.orderly_minus ω).exists_forall_gt T)
      (fun ω ↦ (htraj.orderly_plus ω).exists_forall_gt T) htraj.h_stM htraj.h_stP u ω,
    fun u ↦ coupledStateJS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω ↦ (htraj.orderly_minus ω).exists_forall_gt T)
      (fun ω ↦ (htraj.orderly_plus ω).exists_forall_gt T) htraj.h_stM htraj.h_stP u ω,
    fun u ↦ coupledStateJP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      (fun ω ↦ (htraj.orderly_minus ω).exists_forall_gt T)
      (fun ω ↦ (htraj.orderly_plus ω).exists_forall_gt T) htraj.h_stM htraj.h_stP u ω,
    hjp0, hjm0, hjs0, hjpm, hjmm, hjsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; simp_rw [hD_u, hS_u]; exact hDSi u hu
  · intro u hu; rw [htraj.count_plus u hu.1 ω, htraj.count_minus u hu.1 ω]; exact hjpm_b u hu
  · intro u hu; rw [htraj.count_plus u hu.1 ω, htraj.count_minus u hu.1 ω]; exact hjs_b u hu
  · intro u hu; rw [htraj.count_plus u hu.1 ω, htraj.count_minus u hu.1 ω]; exact hjp_b u hu
  · intro s hs; simp_rw [hD_u]; exact hD_sol s hs
  · intro s hs; simp_rw [hS_u]; exact hS_sol s hs
  · intro u hu; simp_rw [hP_u, hD_u]; exact hP_sol u hu

omit [IsProbabilityMeasure μ] in
/-- Pathwise bounds extracted from `IsControlledStateTrajectory` (`main.tex` Eqs. 1705, 1716,
1728): `δ ≤ S_u`, `0 ≤ λ_u^±`, `|D_u| ≤ |e.d| + ...`, `S_u ≤ e.s + ...`, and `|P_u| ≤ |e.p| + 2|e.d|
+ ...` uniformly on `[0, T]`. -/
theorem IsControlledStateTrajectory.pathwise_bounds
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (hr : 0 < r) (hρ : 0 < ρ)
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    {u : ℝ} (hu : u ∈ Icc 0 T) (ω : Ω) :
    let Ustar := max UA UB
    let K := NPlus u ω + NMinus u ω +
      stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω
    δ ≤ S u ω ∧
    0 ≤ lamMinus u ω ∧ 0 ≤ lamPlus u ω ∧
    |D u ω| ≤ |e.d| + ((1 - η) / 2) * Ustar * K ∧
    S u ω ≤ e.s + Ustar * K ∧
    |P u ω| ≤ |e.p| + 2 * |e.d| + (1 / 2) * Ustar * K := by
  intro Ustar K
  obtain ⟨JPlus, JMinus, JS, JP, hJp0, hJm0, hJS0, hJp_m, hJm_m, hJS_m,
    hDS_int, hJpm_tot, hJS_tot, hJP_tot, hD_sol, hS_sol, hP_sol⟩ := htraj.impact_dynamics ω
  have hsub_u : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
  have hD_bd := resilientTrajectory_abs_le hr hu.1 (hDS_int u hu).1 hJp0 hJm0
    (hJp_m.mono hsub_u) (hJm_m.mono hsub_u) (hJpm_tot u hu) (fun s hs ↦ hD_sol s (hsub_u hs))
  have hS_bd := spreadTrajectory_le hρ htraj.spread_init hu.1 (hDS_int u hu).2 hJS0
    (hJS_m.mono hsub_u) (hJS_tot u hu) (fun s hs ↦ hS_sol s (hsub_u hs))
  have hP_bd := midPriceTrajectory_abs_le (hP_sol u hu) (hJP_tot u hu)
  have hP_comb : |P u ω| ≤ |e.p| + 2 * |e.d| + (1 / 2) * Ustar * K := by
    have hsum : ((1 - η) / 2) * Ustar * K + (η / 2) * Ustar * K = (1 / 2) * Ustar * K := by ring
    dsimp only [Ustar, K] at hsum ⊢; linarith [hD_bd.2, hP_bd]
  exact ⟨hS_bd.1, htraj.int_minus.nonneg hu.1 ω, htraj.int_plus.nonneg hu.1 ω,
    hD_bd.2, hS_bd.2.2, hP_comb⟩

private lemma state_l1Norm_alg_le {e : MarketState} {Ustar C1_tHP C1_tHM C1_HP C1_HM H1Bar C1_E : ℝ}
    (hU : 0 ≤ Ustar) (htHP : 0 ≤ C1_tHP) (htHM : 0 ≤ C1_tHM) (hHP : 0 ≤ C1_HP)
    (hHM : 0 ≤ C1_HM) (hH1 : 0 ≤ H1Bar)
    (hC1E : C1_E = 3 + 2 * Ustar * (C1_tHP + C1_tHM + 2 * H1Bar) + C1_HM + C1_HP) :
    (|e.p| + 3 * |e.d| + |e.s|) +
        2 * Ustar * (C1_tHP * (1 + e.lamPlus) + C1_tHM * (1 + e.lamMinus) + 2 * H1Bar) +
        C1_HM * (1 + e.lamMinus) + C1_HP * (1 + e.lamPlus) ≤
      C1_E * (1 + e.l1Norm) := by
  set A : ℝ := 2 * Ustar * C1_tHP + C1_HP
  set B : ℝ := 2 * Ustar * C1_tHM + C1_HM
  set C : ℝ := 4 * Ustar * H1Bar
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hU) htHP) hHP
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (mul_nonneg zero_le_two hU) htHM) hHM
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hU) hH1
  have hC1E_eq : C1_E = 3 + A + B + C := by dsimp only [A, B, C] at *; linarith
  have h_lhs : (|e.p| + 3 * |e.d| + |e.s|) +
      2 * Ustar * (C1_tHP * (1 + e.lamPlus) + C1_tHM * (1 + e.lamMinus) + 2 * H1Bar) +
      C1_HM * (1 + e.lamMinus) + C1_HP * (1 + e.lamPlus) =
      (|e.p| + 3 * |e.d| + |e.s|) + A * (1 + e.lamPlus) + B * (1 + e.lamMinus) + C := by
    dsimp only [A, B, C]; ring
  rw [hC1E_eq, h_lhs, MarketState.l1Norm_apply]
  have hp := abs_nonneg e.p; have hd := abs_nonneg e.d; have hs := abs_nonneg e.s
  have hm := abs_nonneg e.lamMinus; have hlp := abs_nonneg e.lamPlus
  have h1 : A * (1 + e.lamPlus) ≤ A * (1 + (|e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus|)) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self e.lamPlus]) hA
  have h2 : B * (1 + e.lamMinus) ≤ B * (1 + (|e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus|)) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self e.lamMinus]) hB
  have h3 : C ≤ C * (1 + (|e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus|)) :=
    le_mul_of_one_le_right hC (by linarith)
  have h0 : |e.p| + 3 * |e.d| + |e.s| ≤
      3 * (1 + (|e.p| + |e.d| + |e.s| + |e.lamMinus| + |e.lamPlus|)) := by linarith
  linarith only [h0, h1, h2, h3]

private lemma state_sqNorm_alg_le {e : MarketState}
    {Ustar C2_tHP C2_tHM C2_HP C2_HM H2Bar C2_E : ℝ}
    (htHP : 0 ≤ C2_tHP) (htHM : 0 ≤ C2_tHM) (hHP : 0 ≤ C2_HP)
    (hHM : 0 ≤ C2_HM) (hH2 : 0 ≤ H2Bar)
    (hC2E : C2_E = 14 + 20 * Ustar ^ 2 * (C2_tHP + C2_tHM + 2 * H2Bar) + C2_HM + C2_HP) :
    (3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2) +
        13 * Ustar ^ 2 *
          (C2_tHP * (1 + e.lamPlus ^ 2) + C2_tHM * (1 + e.lamMinus ^ 2) + 2 * H2Bar) +
        C2_HM * (1 + e.lamMinus ^ 2) + C2_HP * (1 + e.lamPlus ^ 2) ≤
      C2_E * (1 + e.sqNorm) := by
  set A : ℝ := 13 * Ustar ^ 2 * C2_tHP + C2_HP
  set B : ℝ := 13 * Ustar ^ 2 * C2_tHM + C2_HM
  set C : ℝ := 26 * Ustar ^ 2 * H2Bar
  have hU2 : 0 ≤ Ustar ^ 2 := sq_nonneg Ustar
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU2) htHP) hHP
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU2) htHM) hHM
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hU2) hH2
  have hC2E_ge : 14 + A + B + C ≤ C2_E := by
    dsimp only [A, B, C]
    linarith only [hC2E, mul_nonneg hU2 htHP, mul_nonneg hU2 htHM, mul_nonneg hU2 hH2]
  have h_lhs : (3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2) +
      13 * Ustar ^ 2 *
        (C2_tHP * (1 + e.lamPlus ^ 2) + C2_tHM * (1 + e.lamMinus ^ 2) + 2 * H2Bar) +
      C2_HM * (1 + e.lamMinus ^ 2) + C2_HP * (1 + e.lamPlus ^ 2) =
      (3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2) +
        A * (1 + e.lamPlus ^ 2) + B * (1 + e.lamMinus ^ 2) + C := by
    dsimp only [A, B, C]; ring
  rw [MarketState.sqNorm_apply, h_lhs]
  set N2 : ℝ := e.p ^ 2 + e.d ^ 2 + e.s ^ 2 + e.lamMinus ^ 2 + e.lamPlus ^ 2
  have hN2_nn : 0 ≤ N2 := by dsimp only [N2]; positivity
  have h1 : A * (1 + e.lamPlus ^ 2) ≤ A * (1 + N2) := mul_le_mul_of_nonneg_left
    (by dsimp only [N2]; linarith only [sq_nonneg e.p, sq_nonneg e.d, sq_nonneg e.s,
      sq_nonneg e.lamMinus]) hA
  have h2 : B * (1 + e.lamMinus ^ 2) ≤ B * (1 + N2) := mul_le_mul_of_nonneg_left
    (by dsimp only [N2]; linarith only [sq_nonneg e.p, sq_nonneg e.d, sq_nonneg e.s,
      sq_nonneg e.lamPlus]) hB
  have h3 : C ≤ C * (1 + N2) := le_mul_of_one_le_right hC (by linarith only [hN2_nn])
  have h4 : 3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2 ≤ 14 * (1 + N2) := by
    dsimp only [N2]; linarith only [sq_nonneg e.p, sq_nonneg e.d, sq_nonneg e.s,
      sq_nonneg e.lamMinus, sq_nonneg e.lamPlus]
  have h5 : (14 + A + B + C) * (1 + N2) ≤ C2_E * (1 + N2) :=
    mul_le_mul_of_nonneg_right hC2E_ge (by linarith only [hN2_nn])
  linarith only [h1, h2, h3, h4, h5]

omit [IsProbabilityMeasure μ] in
private lemma ku_nonneg
    {fB fA : ℝ → ℝ} {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T : ℝ}
    {e : MarketState} {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
    {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    (htraj : IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
      UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ)
    {u : ℝ} (hu : 0 ≤ u) (ω : Ω) :
    0 ≤ NPlus u ω + NMinus u ω + stoppingCountingProcess γ.buyTimes u ω +
      stoppingCountingProcess γ.sellTimes u ω := by
  have hnp : 0 ≤ NPlus u ω := by
    rw [htraj.count_plus u hu ω, seqCountingProcess_eq_epochCount (htraj.orderly_plus ω) u]
    positivity
  have hnm : 0 ≤ NMinus u ω := by
    rw [htraj.count_minus u hu ω, seqCountingProcess_eq_epochCount (htraj.orderly_minus ω) u]
    positivity
  have hhp := stoppingCountingProcess_nonneg γ.buyTimes u ω
  have hhm := stoppingCountingProcess_nonneg γ.sellTimes u ω
  positivity

omit [IsProbabilityMeasure μ] in
private lemma integral_add4 {a b c d : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ ω, a ω + b ω + c ω + d ω ∂μ =
      (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) + (∫ ω, c ω ∂μ) + (∫ ω, d ω ∂μ) := by
  rw [integral_add (f := fun ω ↦ a ω + b ω + c ω) (g := d) ((ha.add hb).add hc) hd,
    integral_add (f := fun ω ↦ a ω + b ω) (g := c) (ha.add hb) hc,
    integral_add (f := a) (g := b) ha hb]

/-- **Proposition A.1 Part 1 (First-moment bounds for the full market state)**
(`\label{PROP:market_making_state_moment_bounds}`, `main.tex` lines 1671–1740):
Under Assumptions 2.2 (`0 < max UA UB`) and 2.3 (`IsSubcriticalHawkes`), with `0 ≤ μMinus, μPlus`,
`0 < r`, `0 < ρ`, `0 ≤ δ`, `η ∈ [0, 1]`, initial domain validity `e.IsDomainValid` (allowing
`e.d : ℝ`), and intervention moment bounds `𝔼[H_t^±] ≤ H1Bar`, there exists `C1_E > 0` depending
only on `(T, θMinus, κMinus, μMinus, θPlus, κPlus, μPlus, UB, UA, H1Bar)` such that for all
`u ∈ Icc 0 T`, `Integrable (fun ω ↦ (E_u ω).l1Norm) μ` and `𝔼[‖E_u‖_1] ≤ C1_E * (1 + e.l1Norm)`.
-/
theorem state_moment_bounds_first {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T H1Bar : ℝ}
    (hT : 0 ≤ T) (hU : 0 < max UA UB)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1) (hH1Bar : 0 ≤ H1Bar) :
    ∃ C1_E : ℝ, 0 < C1_E ∧
      ∀ {fB fA : ℝ → ℝ} {e : MarketState}
        {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ}
        {γ : OptionUnderlyingStrategy Ω} {u : ℝ},
        u ∈ Icc 0 T →
        IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
          UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus
          markMinus markPlus γ →
        (∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
          ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar) →
        (∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
          ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar) →
        Integrable (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm) μ ∧
        ∫ ω, (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm ∂μ ≤
          C1_E * (1 + e.l1Norm) := by
  rw [isSubcriticalHawkes_iff] at hHawkes
  rcases hHawkes with ⟨hthM, hkapM, hsubM, hthP, hkapP, hsubP⟩
  obtain ⟨_, _, hM1⟩ := hawkes_moments_with_intervention_first (ℱ := ℱ) (μ := μ)
    hT hthM hμM hkapM hsubM hH1Bar
  obtain ⟨_, _, hP1⟩ := hawkes_moments_with_intervention_first (ℱ := ℱ) (μ := μ)
    hT hthP hμP hkapP hsubP hH1Bar
  set aM := θMinus - κMinus; set aP := θPlus - κPlus
  set C1_HM := 1 + θMinus * μMinus / aM + κMinus * H1Bar
  set C1_tHM := (1 + θMinus * μMinus * T + κMinus * H1Bar) / aM
  set C1_HP := 1 + θPlus * μPlus / aP + κPlus * H1Bar
  set C1_tHP := (1 + θPlus * μPlus * T + κPlus * H1Bar) / aP
  let Ustar := max UA UB
  let C1_E := 3 + 2 * Ustar * (C1_tHP + C1_tHM + 2 * H1Bar) + C1_HM + C1_HP
  refine ⟨C1_E, by dsimp only [C1_E]; positivity, ?_⟩
  intro fB fA e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ u
    hu htraj hHM hHP
  rcases MarketState.isDomainValid_iff.mp htraj.init_valid with ⟨_, _, hlm0, hlp0⟩
  have hlam_i : ∀ s ∈ Icc 0 T, Integrable (lamMinus s) μ ∧ Integrable (lamPlus s) μ :=
    fun s hs ↦ htraj.lam_integrable hthM.le hkapM hμM hthP.le hkapP hμP
      (fun v hv ↦ (hHM v hv).1) (fun v hv ↦ (hHP v hv).1) hs
  have hbd_M := hM1 hlm0 hu htraj.int_minus htraj.orderly_minus htraj.pos_minus
    htraj.count_minus (fun ω ↦ (isControlled_zero_mono htraj ω).1)
    (fun ω ↦ (isControlled_zero_mono htraj ω).2.2.1) hHM (fun s hs ↦ (hlam_i s hs).1)
    htraj.sde_minus
  have hbd_P := hP1 hlp0 hu htraj.int_plus htraj.orderly_plus htraj.pos_plus
    htraj.count_plus (fun ω ↦ (isControlled_zero_mono htraj ω).2.1)
    (fun ω ↦ (isControlled_zero_mono htraj ω).2.2.2) hHP (fun s hs ↦ (hlam_i s hs).2)
    htraj.sde_plus
  let Ku : Ω → ℝ := fun ω ↦ NPlus u ω + NMinus u ω +
    stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω
  have hKu_nn : ∀ ω, 0 ≤ Ku ω := fun ω ↦ ku_nonneg htraj hu.1 ω
  have hKu_int : Integrable Ku μ :=
    (((htraj.int_plus.integrable_process u).add (htraj.int_minus.integrable_process u)).add
      (hHP u hu).1).add (hHM u hu).1
  have hpt : ∀ ω, (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm ≤
      (|e.p| + 3 * |e.d| + |e.s|) + 2 * Ustar * Ku ω + lamMinus u ω + lamPlus u ω := by
    intro ω
    obtain ⟨hSu_ge, hlm_u, hlp_u, hDu_le, hSu_le, hPu_le⟩ := htraj.pathwise_bounds hr hρ hu ω
    rw [marketStateProcess_apply, MarketState.l1Norm_apply,
      abs_of_nonneg (hδ.trans hSu_ge), abs_of_nonneg hlm_u, abs_of_nonneg hlp_u]
    have hs_abs : e.s ≤ |e.s| := le_abs_self _
    have hcoeff : ((1 - η) / 2) * Ustar * Ku ω + Ustar * Ku ω + (1 / 2) * Ustar * Ku ω ≤
        2 * Ustar * Ku ω := by
      have : (1 - η) / 2 + 1 + 1 / 2 ≤ 2 := by linarith [hη.1]
      nlinarith [mul_nonneg hU.le (hKu_nn ω)]
    dsimp only [Ustar, Ku] at hcoeff ⊢; linarith
  have hmeas_l1 : AEStronglyMeasurable
      (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm) μ := by
    rcases htraj.pds_measurable u with ⟨hPm, hDm, hSm⟩
    rcases hlam_i u hu with ⟨hlm_i, hlp_i⟩
    have heq : (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm) =
        fun ω ↦ |P u ω| + |D u ω| + |S u ω| + |lamMinus u ω| + |lamPlus u ω| := by
      ext ω; simp [marketStateProcess_apply, MarketState.l1Norm_apply]
    rw [heq]
    exact ((((hPm.aestronglyMeasurable.norm.add hDm.aestronglyMeasurable.norm).add
      hSm.aestronglyMeasurable.norm).add hlm_i.aestronglyMeasurable.norm).add
      hlp_i.aestronglyMeasurable.norm)
  let dom1 : Ω → ℝ := fun ω ↦
    (|e.p| + 3 * |e.d| + |e.s|) + 2 * Ustar * Ku ω + lamMinus u ω + lamPlus u ω
  have hdom1_int : Integrable dom1 μ :=
    (((integrable_const _).add (hKu_int.const_mul (2 * Ustar))).add
      (hlam_i u hu).1).add (hlam_i u hu).2
  have hl1_int : Integrable (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm) μ := by
    refine hdom1_int.mono hmeas_l1 (ae_of_all μ fun ω ↦ ?_)
    have hnn := (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm_nonneg
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (hnn.trans (hpt ω))]
    exact hpt ω
  have hEKu : ∫ ω, Ku ω ∂μ ≤ C1_tHP * (1 + e.lamPlus) + C1_tHM * (1 + e.lamMinus) + 2 * H1Bar := by
    have heq := integral_add4 (htraj.int_plus.integrable_process u)
      (htraj.int_minus.integrable_process u) (hHP u hu).1 (hHM u hu).1
    change ∫ ω, Ku ω ∂μ = _ at heq
    linarith [heq, hbd_P.2, hbd_M.2, (hHP u hu).2, (hHM u hu).2]
  have hl1_bound : ∫ ω, (marketStateProcess P D S lamMinus lamPlus u ω).l1Norm ∂μ ≤
      C1_E * (1 + e.l1Norm) := by
    have heq := integral_add4 (integrable_const (|e.p| + 3 * |e.d| + |e.s|))
      (hKu_int.const_mul (2 * Ustar)) (hlam_i u hu).1 (hlam_i u hu).2
    change ∫ ω, dom1 ω ∂μ = _ at heq
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at heq
    have h1 := integral_mono hl1_int hdom1_int hpt
    have hK_mul := mul_le_mul_of_nonneg_left hEKu (by positivity : 0 ≤ 2 * Ustar)
    have h2 := state_l1Norm_alg_le (e := e) (Ustar := Ustar) (C1_tHP := C1_tHP) (C1_tHM := C1_tHM)
      (C1_HP := C1_HP) (C1_HM := C1_HM) (H1Bar := H1Bar) (C1_E := C1_E)
      hU.le (by positivity) (by positivity) (by positivity) (by positivity) hH1Bar rfl
    linarith [h1, heq, hK_mul, hbd_M.1, hbd_P.1, h2]
  exact ⟨hl1_int, hl1_bound⟩

private lemma state_sqNorm_pt_le {p0 d0 s0 Ustar η P D S lm lp nP nM hP hM : ℝ}
    (hU : 0 < Ustar) (hη : 0 ≤ η) (hS_nn : 0 ≤ S) (hK_nn : 0 ≤ nP + nM + hP + hM)
    (hD_le : |D| ≤ |d0| + ((1 - η) / 2) * Ustar * (nP + nM + hP + hM))
    (hS_le : S ≤ s0 + Ustar * (nP + nM + hP + hM))
    (hP_le : |P| ≤ |p0| + 2 * |d0| + (1 / 2) * Ustar * (nP + nM + hP + hM)) :
    P ^ 2 + D ^ 2 + S ^ 2 + lm ^ 2 + lp ^ 2 ≤
      (3 * p0 ^ 2 + 14 * d0 ^ 2 + 2 * s0 ^ 2) +
        13 * Ustar ^ 2 * (nP ^ 2 + nM ^ 2 + hP ^ 2 + hM ^ 2) + lm ^ 2 + lp ^ 2 := by
  set K := nP + nM + hP + hM
  have hD_le' : |D| ≤ |d0| + (1 / 2) * Ustar * K := by
    have : ((1 - η) / 2) * Ustar * K ≤ (1 / 2) * Ustar * K := by
      nlinarith [mul_nonneg hU.le hK_nn]
    linarith only [hD_le, this]
  have hD2 : D ^ 2 ≤ 2 * d0 ^ 2 + (1 / 2) * Ustar ^ 2 * K ^ 2 := by
    rw [← sq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hD_le' 2
    have h2 := sq_add_two_le |d0| ((1 / 2) * Ustar * K)
    have h3 : 2 * |d0| ^ 2 + 2 * ((1 / 2) * Ustar * K) ^ 2 =
        2 * d0 ^ 2 + (1 / 2) * Ustar ^ 2 * K ^ 2 := by rw [sq_abs]; ring
    linarith only [h1, h2, h3]
  have hS2 : S ^ 2 ≤ 2 * s0 ^ 2 + 2 * Ustar ^ 2 * K ^ 2 := by
    have h1 := pow_le_pow_left₀ hS_nn hS_le 2
    have h2 := sq_add_two_le s0 (Ustar * K)
    have h3 : 2 * (Ustar * K) ^ 2 = 2 * Ustar ^ 2 * K ^ 2 := by ring
    linarith only [h1, h2, h3]
  have hP2 : P ^ 2 ≤ 3 * p0 ^ 2 + 12 * d0 ^ 2 + (3 / 4) * Ustar ^ 2 * K ^ 2 := by
    rw [← sq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hP_le 2
    have h2 := sq_add_three_le |p0| (2 * |d0|) ((1 / 2) * Ustar * K)
    have h3 : 3 * |p0| ^ 2 + 3 * (2 * |d0|) ^ 2 + 3 * ((1 / 2) * Ustar * K) ^ 2 =
        3 * p0 ^ 2 + 12 * d0 ^ 2 + (3 / 4) * Ustar ^ 2 * K ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs]; ring
    linarith only [h1, h2, h3]
  have hcoeff : (13 / 4) * Ustar ^ 2 * K ^ 2 ≤
      13 * Ustar ^ 2 * (nP ^ 2 + nM ^ 2 + hP ^ 2 + hM ^ 2) := by
    have h13 := mul_le_mul_of_nonneg_left (sq_add_four_le nP nM hP hM)
      (by positivity : 0 ≤ (13 / 4) * Ustar ^ 2)
    dsimp only [K] at h13 ⊢; linarith only [h13]
  linarith only [hD2, hS2, hP2, hcoeff]

/-- **Proposition A.1 Part 2 (Second-moment bounds for the full market state)**
(`\label{PROP:market_making_state_moment_bounds}`, `main.tex` lines 1686–1784):
If in addition `H^-, H^+` are square-integrable with `𝔼[(H_t^±)²] ≤ H2Bar`, there exists
`C2_E > 0` depending only on `(T, θMinus, κMinus, μMinus, θPlus, κPlus, μPlus, UB, UA,
H1Bar, H2Bar)` such that for all `u ∈ Icc 0 T`, `Integrable (fun ω ↦ (E_u ω).sqNorm) μ` and
`𝔼[‖E_u‖²] ≤ C2_E * (1 + e.sqNorm)`. -/
theorem state_moment_bounds_second
    {θMinus κMinus μMinus θPlus κPlus μPlus UB UA r ρ δ η T H1Bar H2Bar : ℝ}
    (hT : 0 ≤ T) (hU : 0 < max UA UB)
    (hHawkes : IsSubcriticalHawkes θMinus κMinus θPlus κPlus)
    (hμM : 0 ≤ μMinus) (hμP : 0 ≤ μPlus)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (hH1Bar : 0 ≤ H1Bar) (hH2Bar : 0 ≤ H2Bar) :
    ∃ C2_E : ℝ, 0 < C2_E ∧
      ∀ {fB fA : ℝ → ℝ} {e : MarketState}
        {P D S lamMinus lamPlus NMinus NPlus : ℝ → Ω → ℝ}
        {τMinus τPlus markMinus markPlus : ℕ → Ω → ℝ}
        {γ : OptionUnderlyingStrategy Ω} {u : ℝ},
        u ∈ Icc 0 T →
        IsControlledStateTrajectory ℱ μ fB fA θMinus κMinus μMinus θPlus κPlus μPlus
          UB UA r ρ δ η T e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus
          markMinus markPlus γ →
        (∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.sellTimes s) μ ∧
          ∫ ω, stoppingCountingProcess γ.sellTimes s ω ∂μ ≤ H1Bar) →
        (∀ s ∈ Icc 0 T, Integrable (stoppingCountingProcess γ.buyTimes s) μ ∧
          ∫ ω, stoppingCountingProcess γ.buyTimes s ω ∂μ ≤ H1Bar) →
        (∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.sellTimes s) 2 μ ∧
          ∫ ω, (stoppingCountingProcess γ.sellTimes s ω) ^ 2 ∂μ ≤ H2Bar) →
        (∀ s ∈ Icc 0 T, MemLp (stoppingCountingProcess γ.buyTimes s) 2 μ ∧
          ∫ ω, (stoppingCountingProcess γ.buyTimes s ω) ^ 2 ∂μ ≤ H2Bar) →
        Integrable (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).sqNorm) μ ∧
        MemLp (P u) 2 μ ∧ MemLp (D u) 2 μ ∧ MemLp (S u) 2 μ ∧
        ∫ ω, (marketStateProcess P D S lamMinus lamPlus u ω).sqNorm ∂μ ≤
          C2_E * (1 + e.sqNorm) := by
  rw [isSubcriticalHawkes_iff] at hHawkes
  rcases hHawkes with ⟨hthM, hkapM, hsubM, hthP, hkapP, hsubP⟩
  obtain ⟨C2_HM, C2_tHM, _, _, hM2⟩ := hawkes_moments_with_intervention_second (ℱ := ℱ) (μ := μ)
    hT hthM hμM hkapM hsubM hH1Bar hH2Bar
  obtain ⟨C2_HP, C2_tHP, _, _, hP2⟩ := hawkes_moments_with_intervention_second (ℱ := ℱ) (μ := μ)
    hT hthP hμP hkapP hsubP hH1Bar hH2Bar
  let Ustar := max UA UB
  let C2_E := 14 + 20 * Ustar ^ 2 * (C2_tHP + C2_tHM + 2 * H2Bar) + C2_HM + C2_HP
  refine ⟨C2_E, by dsimp only [C2_E]; positivity, ?_⟩
  intro fB fA e P D S lamMinus lamPlus NMinus NPlus τMinus τPlus markMinus markPlus γ u hu
    htraj hHM1 hHP1 hHM2 hHP2
  rcases MarketState.isDomainValid_iff.mp htraj.init_valid with ⟨_, hs0, hlm0, hlp0⟩
  have hlam_i : ∀ s ∈ Icc 0 T, Integrable (lamMinus s) μ ∧ Integrable (lamPlus s) μ :=
    fun s hs ↦ htraj.lam_integrable hthM.le hkapM hμM hthP.le hkapP hμP
      (fun v hv ↦ (hHM1 v hv).1) (fun v hv ↦ (hHP1 v hv).1) hs
  obtain ⟨hlm_L2, hNM_L2, hlm_sq, hNM_sq⟩ := hM2 hlm0 hu htraj.int_minus htraj.orderly_minus
    htraj.pos_minus htraj.count_minus (fun ω ↦ (isControlled_zero_mono htraj ω).1)
    (fun ω ↦ (isControlled_zero_mono htraj ω).2.2.1) hHM1 hHM2
    (fun s hs ↦ (hlam_i s hs).1) htraj.sde_minus
  obtain ⟨hlp_L2, hNP_L2, hlp_sq, hNP_sq⟩ := hP2 hlp0 hu htraj.int_plus htraj.orderly_plus
    htraj.pos_plus htraj.count_plus (fun ω ↦ (isControlled_zero_mono htraj ω).2.1)
    (fun ω ↦ (isControlled_zero_mono htraj ω).2.2.2) hHP1 hHP2
    (fun s hs ↦ (hlam_i s hs).2) htraj.sde_plus
  let Ku : Ω → ℝ := fun ω ↦ NPlus u ω + NMinus u ω +
    stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω
  have hKu_nn : ∀ ω, 0 ≤ Ku ω := fun ω ↦ ku_nonneg htraj hu.1 ω
  have hKu_L2 : MemLp Ku 2 μ :=
    (((hNP_L2.add hNM_L2).add (hHP2 u hu).1).add (hHM2 u hu).1)
  rcases htraj.pds_measurable u with ⟨hPm, hDm, hSm⟩
  have hDu_L2 : MemLp (D u) 2 μ := by
    refine ((memLp_const |e.d|).add (hKu_L2.const_mul Ustar)).mono hDm.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    obtain ⟨_, _, _, hDu_le, _, _⟩ := htraj.pathwise_bounds hr hρ hu ω
    have h1 : ((1 - η) / 2) * Ustar * Ku ω ≤ Ustar * Ku ω := by
      have : (1 - η) / 2 ≤ 1 := by linarith [hη.1]
      nlinarith [mul_nonneg hU.le (hKu_nn ω)]
    have hnn_rhs : 0 ≤ |e.d| + Ustar * Ku ω :=
      add_nonneg (abs_nonneg _) (mul_nonneg hU.le (hKu_nn ω))
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hnn_rhs]
    exact hDu_le.trans (by linarith)
  have hSu_L2 : MemLp (S u) 2 μ := by
    refine ((memLp_const e.s).add (hKu_L2.const_mul Ustar)).mono hSm.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    obtain ⟨hSu_ge, _, _, _, hSu_le, _⟩ := htraj.pathwise_bounds hr hρ hu ω
    have hnn_rhs : 0 ≤ e.s + Ustar * Ku ω := add_nonneg hs0 (mul_nonneg hU.le (hKu_nn ω))
    rw [Real.norm_eq_abs, abs_of_nonneg (hδ.trans hSu_ge), Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg hnn_rhs]
    exact hSu_le
  have hPu_L2 : MemLp (P u) 2 μ := by
    refine ((memLp_const (|e.p| + 2 * |e.d|)).add (hKu_L2.const_mul Ustar)).mono
      hPm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    obtain ⟨_, _, _, _, _, hPu_le⟩ := htraj.pathwise_bounds hr hρ hu ω
    have h1 : (1 / 2) * Ustar * Ku ω ≤ Ustar * Ku ω := by nlinarith [mul_nonneg hU.le (hKu_nn ω)]
    have hnn_rhs : 0 ≤ (|e.p| + 2 * |e.d|) + Ustar * Ku ω :=
      add_nonneg (by positivity) (mul_nonneg hU.le (hKu_nn ω))
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hnn_rhs]
    exact hPu_le.trans (by linarith)
  have hsq_int : Integrable
      (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).sqNorm) μ := by
    have heq : (fun ω ↦ (marketStateProcess P D S lamMinus lamPlus u ω).sqNorm) =
        fun ω ↦ (P u ω) ^ 2 + (D u ω) ^ 2 + (S u ω) ^ 2 + (lamMinus u ω) ^ 2 +
          (lamPlus u ω) ^ 2 := by
      ext ω; simp [marketStateProcess_apply, MarketState.sqNorm_apply]
    rw [heq]
    exact ((((hPu_L2.integrable_sq.add hDu_L2.integrable_sq).add hSu_L2.integrable_sq).add
      hlm_L2.integrable_sq).add hlp_L2.integrable_sq)
  have hpt_sq : ∀ ω, (marketStateProcess P D S lamMinus lamPlus u ω).sqNorm ≤
      (3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2) +
      13 * Ustar ^ 2 * ((NPlus u ω) ^ 2 + (NMinus u ω) ^ 2 +
        (stoppingCountingProcess γ.buyTimes u ω) ^ 2 +
        (stoppingCountingProcess γ.sellTimes u ω) ^ 2) +
      (lamMinus u ω) ^ 2 + (lamPlus u ω) ^ 2 := by
    intro ω
    obtain ⟨hSu_ge, _, _, hDu_le, hSu_le, hPu_le⟩ := htraj.pathwise_bounds hr hρ hu ω
    rw [marketStateProcess_apply, MarketState.sqNorm_apply]
    exact state_sqNorm_pt_le hU hη.1 (hδ.trans hSu_ge) (hKu_nn ω) hDu_le hSu_le hPu_le
  let sumSq : Ω → ℝ := fun ω ↦ (NPlus u ω) ^ 2 + (NMinus u ω) ^ 2 +
    (stoppingCountingProcess γ.buyTimes u ω) ^ 2 + (stoppingCountingProcess γ.sellTimes u ω) ^ 2
  have hsumSq_int : Integrable sumSq μ :=
    (((hNP_L2.integrable_sq.add hNM_L2.integrable_sq).add (hHP2 u hu).1.integrable_sq).add
      (hHM2 u hu).1.integrable_sq)
  have hEsumSq : ∫ ω, sumSq ω ∂μ ≤
      C2_tHP * (1 + e.lamPlus ^ 2) + C2_tHM * (1 + e.lamMinus ^ 2) + 2 * H2Bar := by
    have heq := integral_add4 hNP_L2.integrable_sq hNM_L2.integrable_sq
      (hHP2 u hu).1.integrable_sq (hHM2 u hu).1.integrable_sq
    change ∫ ω, sumSq ω ∂μ = _ at heq
    linarith [heq, hNP_sq, hNM_sq, (hHP2 u hu).2, (hHM2 u hu).2]
  let dom2 : Ω → ℝ := fun ω ↦
    (3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2) + 13 * Ustar ^ 2 * sumSq ω +
      (lamMinus u ω) ^ 2 + (lamPlus u ω) ^ 2
  have hdom2_int : Integrable dom2 μ :=
    (((integrable_const _).add (hsumSq_int.const_mul (13 * Ustar ^ 2))).add
      hlm_L2.integrable_sq).add hlp_L2.integrable_sq
  have hsq_bound : ∫ ω, (marketStateProcess P D S lamMinus lamPlus u ω).sqNorm ∂μ ≤
      C2_E * (1 + e.sqNorm) := by
    have heq := integral_add4 (integrable_const (3 * e.p ^ 2 + 14 * e.d ^ 2 + 2 * e.s ^ 2))
      (hsumSq_int.const_mul (13 * Ustar ^ 2)) hlm_L2.integrable_sq hlp_L2.integrable_sq
    change ∫ ω, dom2 ω ∂μ = _ at heq
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at heq
    have h1 := integral_mono hsq_int hdom2_int hpt_sq
    have hmul := mul_le_mul_of_nonneg_left hEsumSq (by positivity : 0 ≤ 13 * Ustar ^ 2)
    have h2 := state_sqNorm_alg_le (e := e) (Ustar := Ustar) (C2_tHP := C2_tHP) (C2_tHM := C2_tHM)
      (C2_HP := C2_HP) (C2_HM := C2_HM) (H2Bar := H2Bar) (C2_E := C2_E)
      (by positivity) (by positivity) (by positivity) (by positivity) hH2Bar rfl
    linarith [h1, heq, hmul, hlm_sq, hlp_sq, h2]
  exact ⟨hsq_int, hPu_L2, hDu_L2, hSu_L2, hsq_bound⟩

end StateMomentBounds

end Papers.arxiv_2511_02518
