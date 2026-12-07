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

public import Papers.arxiv_2511_02518.CoupledRollMeasurability

/-!
# Coupled Jump-SDE Trajectory Construction and Dynamic Admissibility

Assembles the genuine coupled market state trajectory `(P, D, S)` solving Equations (2.6)–(2.8)
of Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with
hedging-induced market impact* (`main.tex`, `arXiv:2511.02518v2`,
§2.1.3 & Lemma 2.2) from the piecewise rollout `coupledRollFrom` and explicit event sort
`coupledSortEvents`, together with its pathwise specification, slicewise/product measurability,
repaired Lemma 2.2 post-jump invariant (`η = 1`, `d ≤ 0`, `0 ≤ B_0`, `δ ≤ S_0`), and dynamic
bid-size admissibility.

## Main declarations

- **Event assembly & trajectory definition**: `coupledRawEventList`, `coupledSortedEventList`,
  `coupledSortedEventList_pairwise`, `coupledSortedEventList_mem_Ioc`,
  `coupledSortedEventList_filter_length_le`, `coupledState`, `coupledStateP`, `coupledStateD`,
  `coupledStateS`, `coupledStateJPlus`, `coupledStateJMinus`, `coupledStateJS`, `coupledStateJP`.
- **Specification, measurability, & Lemma 2.2 / dynamic admissibility**: `coupledState_spec`,
  `coupledState_measurable`, `coupledState_aestronglyMeasurable_prod`,
  `coupledState_isPostJumpAnchorInvariant_of_eta_one`,
  `coupledState_isDynamicallyAdmissibleBidSizes_of_noSell`, `coupledStateJP_ge_sub`.

## Source correspondence

- `\label{EQN:mid_price_dynamics}`, `\label{EQN:resilient_impact_dynamics}`,
  `\label{EQN:spread_dynamics}` (`main.tex` lines 257–297): `coupledRawEventList`,
  `coupledSortedEventList`, `coupledState*`, `coupledState_spec`.
- `\label{LEM:market_making_positivity_quotes}` (`main.tex` lines 418–467):
  `coupledState_isPostJumpAnchorInvariant_of_eta_one`.

## Formalization notes

See `README.md#formalization-notes` Item 1 for Lemma 2.2's post-jump invariant
`D_{u+} ≤ B_{u+}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section CoupledTrajectoryAssembly

/-- Finite raw list of all active underlying jump events on `(0, T]` coming from exogenous
arrivals `(τMinus, markMinus)`, `(τPlus, markPlus)` and strategy impulses `(γ.sellTimes,
γ.sellSizes)`, `(γ.buyTimes, γ.buySizes)`, truncated at `M_exM, M_exP, M_stM, M_stP`. -/
def coupledRawEventList {Ω : Type*} (τMinus τPlus : ℕ → Ω → ℝ)
    (markMinus markPlus : ℕ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω)
    (T : ℝ) (M_exM M_exP M_stM M_stP : ℕ) (ω : Ω) : List CoupledRawEvent :=
  ((List.range M_exM).filterMap fun k ↦
    if 0 < τMinus k ω ∧ τMinus k ω ≤ T then
      some ⟨τMinus k ω, .exBid, markMinus k ω⟩
    else none) ++
  ((List.range M_exP).filterMap fun l ↦
    if 0 < τPlus l ω ∧ τPlus l ω ≤ T then
      some ⟨τPlus l ω, .exAsk, markPlus l ω⟩
    else none) ++
  ((List.range M_stM).filterMap fun k ↦
    match γ.sellTimes k ω with
    | ⊤ => none
    | (u : ℝ) => if 0 < u ∧ u ≤ T then some ⟨u, .stratSell, γ.sellSizes k ω⟩ else none) ++
  ((List.range M_stP).filterMap fun j ↦
    match γ.buyTimes j ω with
    | ⊤ => none
    | (u : ℝ) => if 0 < u ∧ u ≤ T then some ⟨u, .stratBuy, γ.buySizes j ω⟩ else none)

/-- Time-sorted event list `coupledSortEvents (coupledRawEventList ...)`. -/
def coupledSortedEventList {Ω : Type*} (τMinus τPlus : ℕ → Ω → ℝ)
    (markMinus markPlus : ℕ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω)
    (T : ℝ) (ω : Ω)
    (h_exM : ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) : List CoupledRawEvent :=
  coupledSortEvents (coupledRawEventList τMinus τPlus markMinus markPlus γ T
    (Classical.choose h_exM) (Classical.choose h_exP)
    (Classical.choose h_stM) (Classical.choose h_stP) ω)

lemma coupledSortedEventList_pairwise {Ω : Type*} {τMinus τPlus : ℕ → Ω → ℝ}
    {markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    {T : ℝ} {ω : Ω}
    (h_exM : ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) :
    List.Pairwise (fun a b ↦ a.time ≤ b.time)
      (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω h_exM h_exP h_stM h_stP) :=
  coupledSortEvents_pairwise _

lemma coupledSortedEventList_mem_Ioc {Ω : Type*} {τMinus τPlus : ℕ → Ω → ℝ}
    {markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    {T : ℝ} {ω : Ω}
    (h_exM : ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω)
    {ev : CoupledRawEvent}
    (hev : ev ∈ coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
      h_exM h_exP h_stM h_stP) :
    0 < ev.time ∧ ev.time ≤ T := by
  rw [coupledSortedEventList, mem_coupledSortEvents_iff] at hev
  dsimp only [coupledRawEventList] at hev
  simp only [List.mem_append, List.mem_filterMap, List.mem_range] at hev
  rcases hev with ((⟨k, _, hk⟩ | ⟨l, _, hl⟩) | ⟨k, _, hk⟩) | ⟨j, _, hj⟩
  · split_ifs at hk with h
    cases hk; exact h
  · split_ifs at hl with h
    cases hl; exact h
  · cases hs : γ.sellTimes k ω with
    | top => simp [hs] at hk
    | coe u =>
        simp only [hs] at hk
        split_ifs at hk with h
        cases hk; exact h
  · cases hb : γ.buyTimes j ω with
    | top => simp [hb] at hj
    | coe u =>
        simp only [hb] at hj
        split_ifs at hj with h
        cases hj; exact h

private lemma filter_length_real_seq_le {Ω : Type*} (τ : ℕ → Ω → ℝ) (knd : CoupledJumpKind)
    (sz : ℕ → Ω → ℝ) {T u : ℝ} {ω : Ω} {M : ℕ} (hu : u ≤ T) (hM : ∀ k ≥ M, T < τ k ω) :
    (((((List.range M).filterMap fun k ↦
      if 0 < τ k ω ∧ τ k ω ≤ T then some (CoupledRawEvent.mk (τ k ω) knd (sz k ω)) else none).filter
        (fun ev ↦ ev.time ≤ u)).length) : ℝ) ≤ seqCountingProcess τ u ω := by
  have hnat : ((((List.range M).filterMap fun k ↦
      if 0 < τ k ω ∧ τ k ω ≤ T then some (CoupledRawEvent.mk (τ k ω) knd (sz k ω)) else none).filter
        (fun ev ↦ ev.time ≤ u)).length) ≤
      ∑ k ∈ Finset.range M, if τ k ω ≤ u then 1 else 0 := by
    clear hM
    induction M with
    | zero => simp
    | succ M ih =>
        rw [List.range_succ, List.filterMap_append, List.filter_append, List.length_append,
          Finset.sum_range_succ]
        have hlast : ((([M].filterMap fun k ↦
            if 0 < τ k ω ∧ τ k ω ≤ T then
              some (CoupledRawEvent.mk (τ k ω) knd (sz k ω)) else none).filter
              (fun ev ↦ ev.time ≤ u)).length) ≤ if τ M ω ≤ u then 1 else 0 := by
          simp only [List.filterMap_cons, List.filterMap_nil]
          split_ifs <;> simp_all
        exact Nat.add_le_add ih hlast
  have hcast : (((((List.range M).filterMap fun k ↦
      if 0 < τ k ω ∧ τ k ω ≤ T then some (CoupledRawEvent.mk (τ k ω) knd (sz k ω)) else none).filter
        (fun ev ↦ ev.time ≤ u)).length) : ℝ) ≤
      ∑ k ∈ Finset.range M, if τ k ω ≤ u then (1 : ℝ) else 0 := by exact_mod_cast hnat
  rw [seqCountingProcess_eq_sum_range_of_gt fun k hk ↦ hu.trans_lt (hM k hk)]
  refine hcast.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hle : τ k ω ≤ u <;> simp [Set.indicator, hle]

private lemma filter_length_stop_seq_le {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ)
    (knd : CoupledJumpKind) (sz : ℕ → Ω → ℝ) {T u : ℝ} {ω : Ω} {M : ℕ} (hu : u ≤ T)
    (hM : ∀ k ≥ M, (T : WithTop ℝ) < τ k ω) :
    (((((List.range M).filterMap fun k ↦
      match τ k ω with
      | ⊤ => none
      | (t' : ℝ) =>
        if 0 < t' ∧ t' ≤ T then some (CoupledRawEvent.mk t' knd (sz k ω)) else none).filter
        (fun ev ↦ ev.time ≤ u)).length) : ℝ) ≤ stoppingCountingProcess τ u ω := by
  have hnat : ((((List.range M).filterMap fun k ↦
      match τ k ω with
      | ⊤ => none
      | (t' : ℝ) =>
        if 0 < t' ∧ t' ≤ T then some (CoupledRawEvent.mk t' knd (sz k ω)) else none).filter
        (fun ev ↦ ev.time ≤ u)).length) ≤
      ∑ k ∈ Finset.range M, if τ k ω ≤ (u : WithTop ℝ) then 1 else 0 := by
    clear hM
    induction M with
    | zero => simp
    | succ M ih =>
        rw [List.range_succ, List.filterMap_append, List.filter_append, List.length_append,
          Finset.sum_range_succ]
        have hlast : ((([M].filterMap fun k ↦
            match τ k ω with
            | ⊤ => none
            | (t' : ℝ) =>
              if 0 < t' ∧ t' ≤ T then some (CoupledRawEvent.mk t' knd (sz k ω)) else none).filter
              (fun ev ↦ ev.time ≤ u)).length) ≤ if τ M ω ≤ (u : WithTop ℝ) then 1 else 0 := by
          simp only [List.filterMap_cons, List.filterMap_nil]
          cases hr : τ M ω with
          | top => simp
          | coe r => simp only [WithTop.coe_le_coe]; split_ifs <;> simp_all
        exact Nat.add_le_add ih hlast
  rw [stoppingCountingProcess_eq_sum_range_of_gt
    fun k hk ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hu) (hM k hk)]
  exact_mod_cast hnat

lemma coupledSortedEventList_filter_length_le {Ω : Type*} {τMinus τPlus : ℕ → Ω → ℝ}
    {markMinus markPlus : ℕ → Ω → ℝ} {γ : OptionUnderlyingStrategy Ω}
    {T : ℝ} {ω : Ω}
    (hτM : IsOrderlyJumpSeq (fun k ↦ τMinus k ω))
    (hτP : IsOrderlyJumpSeq (fun l ↦ τPlus l ω))
    (h_stM : ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω)
    {u : ℝ} (hu : u ∈ Icc 0 T) :
    ((coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (hτM.exists_forall_gt T) (hτP.exists_forall_gt T) h_stM h_stP
      |>.filter (fun ev ↦ ev.time ≤ u)).length : ℝ) ≤
      seqCountingProcess τPlus u ω + seqCountingProcess τMinus u ω +
      stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω := by
  have hperm := coupledSortEvents_perm
    (coupledRawEventList τMinus τPlus markMinus markPlus γ T
      (Classical.choose (hτM.exists_forall_gt T)) (Classical.choose (hτP.exists_forall_gt T))
      (Classical.choose h_stM) (Classical.choose h_stP) ω)
  have hfilt_eq : (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (hτM.exists_forall_gt T) (hτP.exists_forall_gt T) h_stM h_stP
      |>.filter (fun ev ↦ ev.time ≤ u)).length =
      ((coupledRawEventList τMinus τPlus markMinus markPlus γ T
        (Classical.choose (hτM.exists_forall_gt T)) (Classical.choose (hτP.exists_forall_gt T))
        (Classical.choose h_stM) (Classical.choose h_stP) ω).filter
          (fun ev ↦ ev.time ≤ u)).length :=
    (hperm.filter _).length_eq
  rw [hfilt_eq]
  dsimp only [coupledRawEventList]
  simp only [List.filter_append, List.length_append, Nat.cast_add]
  have hc1 := filter_length_real_seq_le τMinus .exBid markMinus hu.2
    (Classical.choose_spec (hτM.exists_forall_gt T))
  have hc2 := filter_length_real_seq_le τPlus .exAsk markPlus hu.2
    (Classical.choose_spec (hτP.exists_forall_gt T))
  have hc3 := filter_length_stop_seq_le γ.sellTimes .stratSell γ.sellSizes hu.2
    (Classical.choose_spec h_stM)
  have hc4 := filter_length_stop_seq_le γ.buyTimes .stratBuy γ.buySizes hu.2
    (Classical.choose_spec h_stP)
  linarith

/-- Full coupled state trajectory builder at horizon `T`, solving Equations (2.6)–(2.8) from
initial state `e`, exogenous marked point processes `(τMinus, markMinus)`, `(τPlus, markPlus)`,
and strategy `γ`. For `u < 0`, returns the initial state anchored at `0`. -/
def coupledState {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω)
    (u : ℝ) (ω : Ω) : CoupledJumpState :=
  let st₀ : CoupledJumpState :=
    { anchorTime := 0, p := e.p, d := e.d, s := e.s, jPlus := 0, jMinus := 0, jS := 0, jP := 0 }
  if 0 ≤ u then
    coupledRollFrom fB fA r ρ δ η st₀
      (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) u
  else st₀

/-- Mid-price path `P_u(ω)` extracted from `coupledState`. -/
def coupledStateP {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP u ω).p

/-- Transient-impact path `D_u(ω)` extracted from `coupledState`. -/
def coupledStateD {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP u ω).d

/-- Spread path `S_u(ω)` extracted from `coupledState`. -/
def coupledStateS {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP u ω).s

/-- Upward transient cumulative jump impact `JPlus_u(ω)` extracted from `coupledState`. -/
def coupledStateJPlus {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
    h_exM h_exP h_stM h_stP u ω).jPlus

/-- Downward transient cumulative jump impact `JMinus_u(ω)` extracted from `coupledState`. -/
def coupledStateJMinus {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
    h_exM h_exP h_stM h_stP u ω).jMinus

/-- Cumulative spread jump impact `JS_u(ω)` extracted from `coupledState`. -/
def coupledStateJS {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP u ω).jS

/-- Cumulative permanent mid-price jump impact `JP_u(ω)` extracted from `coupledState`. -/
def coupledStateJP {Ω : Type*} (fB fA : ℝ → ℝ) (r ρ δ η T : ℝ) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) (ω : Ω) : ℝ :=
  (coupledState fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP u ω).jP

/-- Complete pathwise specification theorem for `coupledState*` solving Equations (2.6)–(2.8):
right-continuity on `[0, T]`, existence of left limits on `(0, T]`, exact `JPlus`/`JMinus`/`JS`/`JP`
monotonicity and `max UA UB` jump bounds, integral equations for `(P, D, S)`, and `δ ≤ S_u`. -/
theorem coupledState_spec {Ω : Type*} {fB fA : ℝ → ℝ} {UB UA r ρ δ η T : ℝ}
    {e : MarketState} {τMinus τPlus : ℕ → Ω → ℝ} {markMinus markPlus : ℕ → Ω → ℝ}
    {γ : OptionUnderlyingStrategy Ω}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : η ∈ Icc 0 1) (hδs : δ ≤ e.s)
    (hτM : ∀ ω, IsOrderlyJumpSeq (fun k ↦ τMinus k ω))
    (hτP : ∀ ω, IsOrderlyJumpSeq (fun l ↦ τPlus l ω))
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) :
    let h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω := fun ω ↦ (hτM ω).exists_forall_gt T
    let h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω := fun ω ↦ (hτP ω).exists_forall_gt T
    let P :=
      coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP
    let D :=
      coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP
    let S :=
      coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP
    let JP_p := coupledStateJPlus fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP
    let JM_p := coupledStateJMinus fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP
    let JS_p := coupledStateJS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP
    let JP_m := coupledStateJP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP
    (∀ ω, ∀ u ≥ 0, ContinuousWithinAt (fun v ↦ P v ω) (Ici u) u ∧
      ContinuousWithinAt (fun v ↦ D v ω) (Ici u) u ∧
      ContinuousWithinAt (fun v ↦ S v ω) (Ici u) u) ∧
    (∀ ω, ∀ u > 0, (∃ y, Tendsto (fun v ↦ P v ω) (𝓝[<] u) (𝓝 y)) ∧
      (∃ y, Tendsto (fun v ↦ S v ω) (𝓝[<] u) (𝓝 y))) ∧
    (∀ ω, JP_p 0 ω = 0 ∧ JM_p 0 ω = 0 ∧ JS_p 0 ω = 0 ∧
      MonotoneOn (fun v ↦ JP_p v ω) (Icc 0 T) ∧
      MonotoneOn (fun v ↦ JM_p v ω) (Icc 0 T) ∧
      MonotoneOn (fun v ↦ JS_p v ω) (Icc 0 T) ∧
      (∀ u ∈ Icc 0 T, IntegrableOn (fun v ↦ D v ω) (Ioc 0 u) ∧
        IntegrableOn (fun v ↦ S v ω) (Ioc 0 u)) ∧
      (∀ u ∈ Icc 0 T, JP_p u ω + JM_p u ω ≤ ((1 - η) / 2) * max UA UB *
        (seqCountingProcess τPlus u ω + seqCountingProcess τMinus u ω +
          stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω)) ∧
      (∀ u ∈ Icc 0 T, JS_p u ω ≤ max UA UB *
        (seqCountingProcess τPlus u ω + seqCountingProcess τMinus u ω +
          stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω)) ∧
      (∀ u ∈ Icc 0 T, |JP_m u ω| ≤ (η / 2) * max UA UB *
        (seqCountingProcess τPlus u ω + seqCountingProcess τMinus u ω +
          stoppingCountingProcess γ.buyTimes u ω + stoppingCountingProcess γ.sellTimes u ω)) ∧
      (∀ s ∈ Icc 0 T, D s ω = e.d - r * (∫ v in Ioc 0 s, D v ω) + (JP_p s ω - JM_p s ω)) ∧
      (∀ s ∈ Icc 0 T, S s ω = e.s - ρ * (∫ v in Ioc 0 s, (S v ω - δ)) + JS_p s ω) ∧
      (∀ u ∈ Icc 0 T, P u ω = e.p - e.d + D u ω + JP_m u ω) ∧
      (∀ u ≥ 0, δ ≤ S u ω)) := by
  intro h_exM h_exP P D S JP_p JM_p JS_p JP_m
  have h_prop (ω : Ω) := coupledRollFrom_properties (fB := fB) (fA := fA) (r := r) (ρ := ρ)
    (δ := δ) hbook hη
    (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
      (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω))
    ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩
    (coupledSortedEventList_pairwise _ _ _ _)
    (fun ev hev ↦ (coupledSortedEventList_mem_Ioc _ _ _ _ hev).1.le)
  have hP_eq (ω : Ω) (v : ℝ) (hv : 0 ≤ v) : P v ω = (coupledRollFrom fB fA r ρ δ η
      ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩ (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) v).p := by
    simp [P, coupledStateP, coupledState, hv]
  have hD_eq (ω : Ω) (v : ℝ) (hv : 0 ≤ v) : D v ω = (coupledRollFrom fB fA r ρ δ η
      ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩ (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) v).d := by
    simp [D, coupledStateD, coupledState, hv]
  have hS_eq (ω : Ω) (v : ℝ) (hv : 0 ≤ v) : S v ω = (coupledRollFrom fB fA r ρ δ η
      ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩ (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) v).s := by
    simp [S, coupledStateS, coupledState, hv]
  refine ⟨?_, ?_, ?_⟩
  · intro ω u hu
    rcases (h_prop ω).1 u hu with ⟨hp, hd, hs⟩
    have hIci : ∀ᶠ v in 𝓝[Ici u] u, 0 ≤ v :=
      eventually_nhdsWithin_of_forall fun _ hv ↦ hu.trans hv
    exact ⟨hp.congr_of_eventuallyEq (hIci.mono fun v hv ↦ hP_eq ω v hv) (hP_eq ω u hu),
      hd.congr_of_eventuallyEq (hIci.mono fun v hv ↦ hD_eq ω v hv) (hD_eq ω u hu),
      hs.congr_of_eventuallyEq (hIci.mono fun v hv ↦ hS_eq ω v hv) (hS_eq ω u hu)⟩
  · intro ω u hu
    rcases (h_prop ω).2.1 u hu with ⟨⟨yp, hyp⟩, ⟨ys, hys⟩⟩
    have hIoo : ∀ᶠ v in 𝓝[<] u, 0 ≤ v :=
      Eventually.mono (Ioo_mem_nhdsLT hu) fun v hv ↦ hv.1.le
    exact ⟨⟨yp, hyp.congr' (hIoo.mono fun v hv ↦ (hP_eq ω v hv).symm)⟩,
      ⟨ys, hys.congr' (hIoo.mono fun v hv ↦ (hS_eq ω v hv).symm)⟩⟩
  · intro ω
    have h0_ev : coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω) = [] ∨
        ∃ ev rest, coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
          (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω) = ev :: rest ∧ 0 < ev.time := by
      cases hL : coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
          (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω) with
      | nil => left; rfl
      | cons ev rest =>
          exact Or.inr ⟨ev, rest, rfl,
            (coupledSortedEventList_mem_Ioc _ _ _ _ (hL ▸ List.mem_cons_self)).1⟩
    have hR0_st : coupledRollFrom fB fA r ρ δ η ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩
        (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
          (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) 0 = ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩ := by
      rcases h0_ev with hnil | ⟨ev, rest, heq, hpos⟩
      · simp [hnil, coupledRollFrom_nil, interJumpMidPrice_apply,
          interJumpResilient_apply, interJumpSpread_apply]
      · simp [heq, coupledRollFrom_cons, hpos.not_ge, interJumpMidPrice_apply,
          interJumpResilient_apply, interJumpSpread_apply]
    have hJP0 : JP_p 0 ω = 0 := by simp [JP_p, coupledStateJPlus, coupledState, hR0_st]
    have hJM0 : JM_p 0 ω = 0 := by simp [JM_p, coupledStateJMinus, coupledState, hR0_st]
    have hJS0 : JS_p 0 ω = 0 := by simp [JS_p, coupledStateJS, coupledState, hR0_st]
    have hU_nn : 0 ≤ max UA UB :=
      le_trans (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).1.le (le_max_right _ _)
    have h1η_nn : 0 ≤ (1 - η) / 2 := by linarith [hη.2]
    have hη2_nn : 0 ≤ η / 2 := by linarith [hη.1]
    refine ⟨hJP0, hJM0, hJS0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [JP_p, coupledStateJPlus, coupledState, hu.1, hv.1, ↓reduceIte]
      exact ((h_prop ω).2.2.1 hu.1 huv).1
    · intro u hu v hv huv
      simp only [JM_p, coupledStateJMinus, coupledState, hu.1, hv.1, ↓reduceIte]
      exact ((h_prop ω).2.2.1 hu.1 huv).2.1
    · intro u hu v hv huv
      simp only [JS_p, coupledStateJS, coupledState, hu.1, hv.1, ↓reduceIte]
      exact ((h_prop ω).2.2.1 hu.1 huv).2.2
    · intro u hu
      rcases (h_prop ω).2.2.2.2.1 u hu.1 with ⟨hDi, hSi, _⟩
      exact ⟨hDi.congr_fun (fun v hv ↦ (hD_eq ω v hv.1.le).symm) measurableSet_Ioc,
        hSi.congr_fun (fun v hv ↦ (hS_eq ω v hv.1.le).symm) measurableSet_Ioc⟩
    · intro u hu
      have hb := ((h_prop ω).2.2.2.1 u hu.1).2.2.2.1
      have hlen := coupledSortedEventList_filter_length_le (markMinus := markMinus)
        (markPlus := markPlus) (hτM ω) (hτP ω) (h_stM ω) (h_stP ω) hu
      simp only [JP_p, JM_p, coupledStateJPlus, coupledStateJMinus, coupledState, hu.1, ↓reduceIte]
      simp only [sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hlen (mul_nonneg h1η_nn hU_nn))
    · intro u hu
      have hb := ((h_prop ω).2.2.2.1 u hu.1).2.2.2.2.1
      have hlen := coupledSortedEventList_filter_length_le (markMinus := markMinus)
        (markPlus := markPlus) (hτM ω) (hτP ω) (h_stM ω) (h_stP ω) hu
      simp only [JS_p, coupledStateJS, coupledState, hu.1, ↓reduceIte]
      simp only [sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hlen hU_nn)
    · intro u hu
      have hb := ((h_prop ω).2.2.2.1 u hu.1).2.2.2.2.2
      have hlen := coupledSortedEventList_filter_length_le (markMinus := markMinus)
        (markPlus := markPlus) (hτM ω) (hτP ω) (h_stM ω) (h_stP ω) hu
      simp only [JP_m, coupledStateJP, coupledState, hu.1, ↓reduceIte]
      simp only [sub_zero] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hlen (mul_nonneg hη2_nn hU_nn))
    · intro s hs
      have hsol := ((h_prop ω).2.2.2.2.1 s hs.1).2.2.1
      rw [setIntegral_congr_fun measurableSet_Ioc (fun v hv ↦ hD_eq ω v hv.1.le)]
      simpa [D, JP_p, JM_p, coupledStateD, coupledStateJPlus, coupledStateJMinus, coupledState,
        hs.1] using hsol
    · intro s hs
      have hsol := ((h_prop ω).2.2.2.2.1 s hs.1).2.2.2.1
      have hSeq : EqOn (fun v ↦ S v ω - δ) (fun v ↦ (coupledRollFrom fB fA r ρ δ η
          ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩ (coupledSortedEventList τMinus τPlus markMinus markPlus
            γ T ω (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) v).s - δ) (Ioc 0 s) :=
        fun v hv ↦ by dsimp only; rw [hS_eq ω v hv.1.le]
      rw [setIntegral_congr_fun measurableSet_Ioc hSeq]
      simpa [S, JS_p, coupledStateS, coupledStateJS, coupledState, hs.1] using hsol
    · intro u hu
      have hsol := ((h_prop ω).2.2.2.2.1 u hu.1).2.2.2.2
      simpa [P, D, JP_m, coupledStateP, coupledStateD, coupledStateJP, coupledState, hu.1]
        using hsol
    · intro u hu
      simpa [S, coupledStateS, coupledState, hu] using (h_prop ω).2.2.2.2.2 hδs u hu

/-- Slicewise `mΩ`-measurability of `coupledStateP`, `coupledStateD`, `coupledStateS` for all `u`.
-/
theorem coupledState_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {fB fA : ℝ → ℝ} {UB UA r ρ δ η T : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (e : MarketState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (hτM_m : ∀ k, Measurable (τMinus k)) (hτP_m : ∀ l, Measurable (τPlus l))
    (hmM_m : ∀ k, Measurable (markMinus k)) (hmP_m : ∀ l, Measurable (markPlus l))
    (hsell_st : ∀ k, ∃ hν : IsStoppingTime ℱ (γ.sellTimes k),
      Measurable[hν.measurableSpace] (γ.sellSizes k))
    (hbuy_st : ∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
      Measurable[hτ.measurableSpace] (γ.buySizes j))
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω) (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) (u : ℝ) :
    Measurable (coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u) ∧
    Measurable (coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u) ∧
    Measurable (coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u) := by
  by_cases hu : 0 ≤ u
  · have hm := measurable_coupledRollFrom_of_sorted (ℱ := ℱ) (r := r) (ρ := ρ) (δ := δ) (η := η)
      (T := T) hbook ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩ τMinus τPlus markMinus markPlus γ
      hτM_m hτP_m hmM_m hmP_m hsell_st hbuy_st h_exM h_exP h_stM h_stP u
    let roll := fun ω ↦ (coupledRollFrom fB fA r ρ δ η ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩
      (coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
        (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)) u)
    have hP_eq : coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u = fun ω ↦ (roll ω).p := by
      ext ω; simp [coupledStateP, coupledState, hu, roll, coupledSortedEventList]
    have hD_eq : coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u = fun ω ↦ (roll ω).d := by
      ext ω; simp [coupledStateD, coupledState, hu, roll, coupledSortedEventList]
    have hS_eq : coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u = fun ω ↦ (roll ω).s := by
      ext ω; simp [coupledStateS, coupledState, hu, roll, coupledSortedEventList]
    exact ⟨hP_eq ▸ hm.1, hD_eq ▸ hm.2.1, hS_eq ▸ hm.2.2.1⟩
  · have hP_eq : coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u = fun _ ↦ e.p := by ext ω; simp [coupledStateP, coupledState, hu]
    have hD_eq : coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u = fun _ ↦ e.d := by ext ω; simp [coupledStateD, coupledState, hu]
    have hS_eq : coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u = fun _ ↦ e.s := by ext ω; simp [coupledStateS, coupledState, hu]
    exact ⟨hP_eq ▸ measurable_const, hD_eq ▸ measurable_const, hS_eq ▸ measurable_const⟩

/-- Joint product `AEStronglyMeasurable` of `coupledStateP`, `coupledStateD`, `coupledStateS` on
`(volume.restrict (Ioc t T)).prod μ` via `aestronglyMeasurable_prod_of_rightContinuous`. -/
theorem coupledState_aestronglyMeasurable_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} [SFinite μ]
    {fB fA : ℝ → ℝ} {UB UA r ρ δ η t T : ℝ} {e : MarketState} (ht : 0 ≤ t) (htT : t ≤ T)
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : η ∈ Icc 0 1) (hδs : δ ≤ e.s)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (hτM : ∀ ω, IsOrderlyJumpSeq (fun k ↦ τMinus k ω))
    (hτP : ∀ ω, IsOrderlyJumpSeq (fun l ↦ τPlus l ω))
    (hτM_m : ∀ k, Measurable (τMinus k)) (hτP_m : ∀ l, Measurable (τPlus l))
    (hmM_m : ∀ k, Measurable (markMinus k)) (hmP_m : ∀ l, Measurable (markPlus l))
    (hsell_st : ∀ k, ∃ hν : IsStoppingTime ℱ (γ.sellTimes k),
      Measurable[hν.measurableSpace] (γ.sellSizes k))
    (hbuy_st : ∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
      Measurable[hτ.measurableSpace] (γ.buySizes j))
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) :
    let h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω := fun ω ↦ (hτM ω).exists_forall_gt T
    let h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω := fun ω ↦ (hτP ω).exists_forall_gt T
    let P :=
      coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP
    let D :=
      coupledStateD fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP
    let S :=
      coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP
    AEStronglyMeasurable (uncurry P) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry D) ((volume.restrict (Ioc t T)).prod μ) ∧
    AEStronglyMeasurable (uncurry S) ((volume.restrict (Ioc t T)).prod μ) := by
  intro h_exM h_exP P D S
  have hm (u : ℝ) := coupledState_measurable (ℱ := ℱ) (r := r) (ρ := ρ) (δ := δ) (η := η) (T := T)
    hbook e τMinus τPlus markMinus markPlus γ hτM_m hτP_m hmM_m hmP_m hsell_st hbuy_st
    h_exM h_exP h_stM h_stP u
  have hrc := (coupledState_spec (r := r) (ρ := ρ) (δ := δ) (T := T) (e := e)
    (markMinus := markMinus) (markPlus := markPlus) hbook hη hδs hτM hτP h_stM h_stP).1
  refine ⟨aestronglyMeasurable_prod_of_rightContinuous htT
      (fun u _ ↦ (hm u).1.aestronglyMeasurable) (fun ω u hu ↦ (hrc ω u (ht.trans hu.1)).1),
    aestronglyMeasurable_prod_of_rightContinuous htT
      (fun u _ ↦ (hm u).2.1.aestronglyMeasurable) (fun ω u hu ↦ (hrc ω u (ht.trans hu.1)).2.1),
    aestronglyMeasurable_prod_of_rightContinuous htT
      (fun u _ ↦ (hm u).2.2.aestronglyMeasurable) (fun ω u hu ↦ (hrc ω u (ht.trans hu.1)).2.2)⟩

private lemma coupledRollFrom_anchorInvariant_of_eta_one {fB fA : ℝ → ℝ} {UB UA r ρ δ : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    ∀ (evs : List CoupledRawEvent) (st₀ : CoupledJumpState) (ω_u : ℝ),
      List.Pairwise (fun a b ↦ a.time ≤ b.time) evs →
      (∀ ev ∈ evs, st₀.anchorTime ≤ ev.time) →
      0 ≤ st₀.anchorTime → 0 ≤ bestBid st₀.p st₀.s → st₀.d ≤ 0 → δ ≤ st₀.s →
      st₀.anchorTime ≤ ω_u →
      let st' := coupledRollFrom fB fA r ρ δ 1 st₀ evs ω_u
      0 ≤ bestBid st'.p st'.s ∧ st'.d ≤ 0 ∧ δ ≤ st'.s := by
  intro evs
  induction evs with
  | nil =>
      intro st₀ u _ _ _ hb0 hd0 hs0 hle
      rw [coupledRollFrom_nil, coupledInterJumpAdvance_apply]
      have hbn : 0 ≤ bestBid (interJumpMidPrice r st₀.p st₀.d st₀.anchorTime u)
          (interJumpSpread ρ δ st₀.s st₀.anchorTime u) := by
        rw [← interJumpBid_apply]; exact interJumpBid_nonneg hr hρ hs0 hle hb0 (hd0.trans hb0)
      have hdn : interJumpResilient r st₀.d st₀.anchorTime u ≤ 0 := by
        rw [interJumpResilient_apply]; exact mul_nonpos_of_nonpos_of_nonneg hd0 (Real.exp_nonneg _)
      exact ⟨hbn, hdn, le_interJumpSpread (ρ := ρ) (u := st₀.anchorTime) (t := u) st₀.s hs0⟩
  | cons ev rest ih =>
      intro st₀ u hpair hge_all hanc0 hb0 hd0 hs0 hle
      rw [coupledRollFrom_cons]
      have hev_anc : st₀.anchorTime ≤ ev.time := hge_all ev List.mem_cons_self
      have hev0 : 0 ≤ ev.time := hanc0.trans hev_anc
      rcases ev with ⟨et, ek, em⟩
      dsimp only at hev_anc hev0
      by_cases hev_u : et ≤ u
      · simp only [hev_u, ↓reduceIte]
        let pre := coupledInterJumpAdvance r ρ δ st₀ et
        have hpre_p : pre.p = interJumpMidPrice r st₀.p st₀.d st₀.anchorTime et := by
          simp [pre, coupledInterJumpAdvance_apply]
        have hpre_d_eq : pre.d = interJumpResilient r st₀.d st₀.anchorTime et := by
          simp [pre, coupledInterJumpAdvance_apply]
        have hpre_s_eq : pre.s = interJumpSpread ρ δ st₀.s st₀.anchorTime et := by
          simp [pre, coupledInterJumpAdvance_apply]
        have hpre_b : 0 ≤ bestBid pre.p pre.s := by
          rw [hpre_p, hpre_s_eq, ← interJumpBid_apply]
          exact interJumpBid_nonneg hr hρ hs0 hev_anc hb0 (hd0.trans hb0)
        have hpre_d : pre.d ≤ 0 := by
          rw [hpre_d_eq, interJumpResilient_apply]
          exact mul_nonpos_of_nonpos_of_nonneg hd0 (Real.exp_nonneg _)
        have hpre_s : δ ≤ pre.s := by rw [hpre_s_eq]; exact le_interJumpSpread st₀.s hs0
        let st₁ := coupledJumpStep fB fA r ρ δ 1 st₀ ⟨et, ek, em⟩
        have hst₁_anc : st₁.anchorTime = et := by cases ek <;> simp [st₁]
        have hinvA0 := invLiquidityAsk_zero fA
        have hinvB0 := invLiquidityBid_zero fB
        have hst₁_b : 0 ≤ bestBid st₁.p st₁.s := by
          cases ek
          · simp only [st₁, coupledJumpStep_exBid]
            have hq : max 0 (min em 1) * cumLiquidityBid fB (bestBid pre.p pre.s) ∈
                Icc 0 (cumLiquidityBid fB (bestBid pre.p pre.s)) := by
              have hc := cumLiquidityBid_nonneg hbook.integrable (bestBid pre.p pre.s)
              exact ⟨mul_nonneg (le_max_left _ _) hc,
                mul_le_of_le_one_left hc (max_le zero_le_one (min_le_right _ _))⟩
            change 0 ≤ bestBid (jumpMidPrice fB fA pre.p
                (max 0 (min em 1) * cumLiquidityBid fB (bestBid pre.p pre.s)) 0)
              (jumpSpread fB fA pre.s
                (max 0 (min em 1) * cumLiquidityBid fB (bestBid pre.p pre.s)) 0)
            rw [bestBid_jumpMidPrice_jumpSpread]
            exact jumpBid_nonneg fB hpre_b hq
          · simp only [st₁, coupledJumpStep_exAsk, bestBid_apply, jumpMidPrice_apply,
              jumpSpread_apply, hinvB0, sub_zero]
            change 0 ≤ pre.p + _ / 2 - (pre.s + _ + 0) / 2
            rw [bestBid_apply] at hpre_b; linarith
          · simp only [st₁, coupledJumpStep_stratSell]
            have hq : max 0 (min em (cumLiquidityBid fB (bestBid pre.p pre.s))) ∈
                Icc 0 (cumLiquidityBid fB (bestBid pre.p pre.s)) :=
              ⟨le_max_left _ _,
                max_le (cumLiquidityBid_nonneg hbook.integrable _) (min_le_right _ _)⟩
            change 0 ≤ bestBid (jumpMidPrice fB fA pre.p
                (max 0 (min em (cumLiquidityBid fB (bestBid pre.p pre.s)))) 0)
              (jumpSpread fB fA pre.s
                (max 0 (min em (cumLiquidityBid fB (bestBid pre.p pre.s)))) 0)
            rw [bestBid_jumpMidPrice_jumpSpread]
            exact jumpBid_nonneg fB hpre_b hq
          · simp only [st₁, coupledJumpStep_stratBuy, bestBid_apply, jumpMidPrice_apply,
              jumpSpread_apply, hinvB0, sub_zero]
            change 0 ≤ pre.p + _ / 2 - (pre.s + _ + 0) / 2
            rw [bestBid_apply] at hpre_b; linarith
        have hst₁_d : st₁.d ≤ 0 := by
          cases ek <;> simp only [st₁, coupledJumpStep_exBid, coupledJumpStep_exAsk,
            coupledJumpStep_stratSell, coupledJumpStep_stratBuy, jumpResilient_apply]
          all_goals
            change pre.d + _ ≤ 0
            linarith [hpre_d]
        have hst₁_s : δ ≤ st₁.s := by
          cases ek
          · simp only [st₁, coupledJumpStep_exBid, jumpSpread_apply]
            have hi := invLiquidityBid_nonneg fB
              (max 0 (min em 1) * cumLiquidityBid fB (bestBid pre.p pre.s))
            have ha := invLiquidityAsk_nonneg fA 0
            change δ ≤ pre.s + invLiquidityAsk fA 0 + _
            linarith
          · simp only [st₁, coupledJumpStep_exAsk, jumpSpread_apply]
            have ha := invLiquidityAsk_nonneg fA (max 0 (min em 1) * totalLiquidityAsk fA)
            have hi := invLiquidityBid_nonneg fB 0
            change δ ≤ pre.s + _ + invLiquidityBid fB 0
            linarith
          · simp only [st₁, coupledJumpStep_stratSell, jumpSpread_apply]
            have hi := invLiquidityBid_nonneg fB
              (max 0 (min em (cumLiquidityBid fB (bestBid pre.p pre.s))))
            have ha := invLiquidityAsk_nonneg fA 0
            change δ ≤ pre.s + invLiquidityAsk fA 0 + _
            linarith
          · simp only [st₁, coupledJumpStep_stratBuy, jumpSpread_apply]
            have ha := invLiquidityAsk_nonneg fA (max 0 (min em (totalLiquidityAsk fA)))
            have hi := invLiquidityBid_nonneg fB 0
            change δ ≤ pre.s + _ + invLiquidityBid fB 0
            linarith
        exact ih st₁ u hpair.tail
          (fun ev' hev' ↦ hst₁_anc ▸ List.rel_of_pairwise_cons hpair hev')
          (hst₁_anc ▸ hev0) hst₁_b hst₁_d hst₁_s (hst₁_anc ▸ hev_u)
      · simp only [hev_u, ↓reduceIte, coupledInterJumpAdvance_apply]
        have hbn : 0 ≤ bestBid (interJumpMidPrice r st₀.p st₀.d st₀.anchorTime u)
            (interJumpSpread ρ δ st₀.s st₀.anchorTime u) := by
          rw [← interJumpBid_apply]; exact interJumpBid_nonneg hr hρ hs0 hle hb0 (hd0.trans hb0)
        have hdn : interJumpResilient r st₀.d st₀.anchorTime u ≤ 0 := by
          rw [interJumpResilient_apply]
          exact mul_nonpos_of_nonpos_of_nonneg hd0 (Real.exp_nonneg _)
        exact ⟨hbn, hdn, le_interJumpSpread (ρ := ρ) (u := st₀.anchorTime) (t := u) st₀.s hs0⟩

/-- When `η = 1` (pure permanent impact), `e.d ≤ 0`, `0 ≤ bestBid e.p e.s`, and `δ ≤ e.s`,
`coupledState*` satisfies `IsPostJumpAnchorInvariant` on `[0, T]` (`main.tex` Lemma 2.2). -/
theorem coupledState_isPostJumpAnchorInvariant_of_eta_one {Ω : Type*}
    {fB fA : ℝ → ℝ} {UB UA r ρ δ T : ℝ} {e : MarketState}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hb0 : 0 ≤ bestBid e.p e.s) (hd0 : e.d ≤ 0) (hs0 : δ ≤ e.s)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω) :
    IsPostJumpAnchorInvariant r ρ δ T
      (coupledStateP fB fA r ρ δ 1 T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP)
      (coupledStateD fB fA r ρ δ 1 T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP)
      (coupledStateS fB fA r ρ δ 1 T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP) := by
  rw [isPostJumpAnchorInvariant_iff]
  intro ω u hu
  let st₀ : CoupledJumpState := ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩
  let evs := coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
    (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)
  let stU := coupledRollFrom fB fA r ρ δ 1 st₀ evs u
  have hroll := coupledRollFrom_anchorInvariant_of_eta_one (r := r) (ρ := ρ) (δ := δ) hbook
    hr hρ evs st₀ u (coupledSortedEventList_pairwise _ _ _ _)
    (fun ev hev ↦ (coupledSortedEventList_mem_Ioc _ _ _ _ hev).1.le)
    le_rfl hb0 hd0 hs0 hu.1
  rcases hroll with ⟨hb_u, hd_u, hs_u⟩
  have hP_eq : coupledStateP fB fA r ρ δ 1 T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u ω = stU.p := by
    simp [coupledStateP, coupledState, hu.1, stU, st₀, evs]
  have hS_eq : coupledStateS fB fA r ρ δ 1 T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u ω = stU.s := by
    simp [coupledStateS, coupledState, hu.1, stU, st₀, evs]
  have hD_eq : coupledStateD fB fA r ρ δ 1 T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u ω = stU.d := by
    simp [coupledStateD, coupledState, hu.1, stU, st₀, evs]
  refine ⟨u, ⟨hu.1, le_rfl⟩, hP_eq.symm ▸ hS_eq.symm ▸ hb_u, ?_, hS_eq.symm ▸ hs_u,
    by rw [interJumpMidPrice_self], by rw [interJumpSpread_self]⟩
  rw [hD_eq, hP_eq, hS_eq]
  exact hd_u.trans hb_u

/-- Any strategy with no active sell impulses on `[t, T]` is trivially dynamically bid-admissible
on `coupledState*`. -/
theorem coupledState_isDynamicallyAdmissibleBidSizes_of_noSell {Ω : Type*}
    {fB fA : ℝ → ℝ} {r ρ δ η T t : ℝ} {e : MarketState}
    {τMinus τPlus : ℕ → Ω → ℝ} {markMinus markPlus : ℕ → Ω → ℝ}
    {γ : OptionUnderlyingStrategy Ω}
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω)
    (hno : ∀ k ω, (T : WithTop ℝ) < γ.sellTimes k ω) :
    IsDynamicallyAdmissibleBidSizes fB
      (coupledStateP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP)
      (coupledStateS fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ h_exM h_exP h_stM h_stP)
      γ t T := by
  rw [isDynamicallyAdmissibleBidSizes_iff]
  intro k ω _ hle
  exact absurd hle (not_le_of_gt (hno k ω))

private lemma coupledRollFrom_jP_ge {fB fA : ℝ → ℝ} {UB UA r ρ δ η invMin : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : 0 ≤ η) :
    ∀ (evs : List CoupledRawEvent) (st₀ : CoupledJumpState) (u : ℝ),
      List.Pairwise (fun a b ↦ a.time ≤ b.time) evs →
      (∀ ev ∈ evs, ev.kind = .stratBuy →
        invMin ≤ invLiquidityAsk fA (max 0 (min ev.sizeOrMark (totalLiquidityAsk fA)))) →
      (∀ ev ∈ evs, ev.kind ≠ .stratSell) →
      (st₀.jP : ℝ) +
        (η / 2) * invMin * ((evs.filter (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length) -
        (η / 2) * UB * ((evs.filter (fun ev ↦ ev.kind = .exBid ∧ ev.time ≤ u)).length) ≤
        (coupledRollFrom fB fA r ρ δ η st₀ evs u).jP := by
  intro evs
  induction evs with
  | nil =>
      intro st₀ u _ _ _
      simp [coupledRollFrom_nil]
  | cons ev rest ih =>
      intro st₀ u hpair hbuy hnosell
      have hbuy_rest : ∀ ev' ∈ rest, ev'.kind = .stratBuy →
          invMin ≤ invLiquidityAsk fA (max 0 (min ev'.sizeOrMark (totalLiquidityAsk fA))) :=
        fun ev' hev' ↦ hbuy ev' (List.mem_cons_of_mem ev hev')
      have hnosell_rest : ∀ ev' ∈ rest, ev'.kind ≠ .stratSell :=
        fun ev' hev' ↦ hnosell ev' (List.mem_cons_of_mem ev hev')
      have htail := ih (coupledJumpStep fB fA r ρ δ η st₀ ev) u hpair.tail hbuy_rest hnosell_rest
      rw [coupledRollFrom_cons]
      by_cases hev_u : ev.time ≤ u
      · simp only [hev_u, ↓reduceIte]
        have hfb_cons :
            (List.filter (fun ev ↦ decide (ev.kind = CoupledJumpKind.stratBuy ∧ ev.time ≤ u))
              (ev :: rest)).length =
            (if ev.kind = .stratBuy then 1 else 0) +
              (List.filter (fun ev ↦ decide (ev.kind = CoupledJumpKind.stratBuy ∧ ev.time ≤ u))
                rest).length := by
          rw [List.filter_cons]
          by_cases hkb : ev.kind = .stratBuy <;> simp [hkb, hev_u, Nat.add_comm]
        have hfe_cons :
            (List.filter (fun ev ↦ decide (ev.kind = CoupledJumpKind.exBid ∧ ev.time ≤ u))
              (ev :: rest)).length =
            (if ev.kind = .exBid then 1 else 0) +
              (List.filter (fun ev ↦ decide (ev.kind = CoupledJumpKind.exBid ∧ ev.time ≤ u))
                rest).length := by
          rw [List.filter_cons]
          by_cases hke : ev.kind = .exBid <;> simp [hke, hev_u, Nat.add_comm]
        rw [hfb_cons, hfe_cons]
        cases hk : ev.kind
        · have hev_eq : ev = ⟨ev.time, .exBid, ev.sizeOrMark⟩ := by cases ev; simp_all
          have hstep_eq : (coupledJumpStep fB fA r ρ δ η st₀ ev).jP =
              st₀.jP - (η / 2) * invLiquidityBid fB (max 0 (min ev.sizeOrMark 1) *
                cumLiquidityBid fB (bestBid (interJumpMidPrice r st₀.p st₀.d st₀.anchorTime ev.time)
                  (interJumpSpread ρ δ st₀.s st₀.anchorTime ev.time))) := by
            conv_lhs => rw [hev_eq]
            simp [coupledJumpStep_exBid]
          have hcum_nn := cumLiquidityBid_nonneg hbook.integrable
            (bestBid (interJumpMidPrice r st₀.p st₀.d st₀.anchorTime ev.time)
              (interJumpSpread ρ δ st₀.s st₀.anchorTime ev.time))
          have hq_mem : max 0 (min ev.sizeOrMark 1) *
                cumLiquidityBid fB
                  (bestBid (interJumpMidPrice r st₀.p st₀.d st₀.anchorTime ev.time)
                    (interJumpSpread ρ δ st₀.s st₀.anchorTime ev.time)) ∈
              Icc 0 (cumLiquidityBid fB
                (bestBid (interJumpMidPrice r st₀.p st₀.d st₀.anchorTime ev.time)
                  (interJumpSpread ρ δ st₀.s st₀.anchorTime ev.time))) :=
            ⟨mul_nonneg (le_max_left _ _) hcum_nn,
              mul_le_of_le_one_left hcum_nn (max_le zero_le_one (min_le_right _ _))⟩
          have himp_le := (invLiquidityBid_mem_Icc hbook hq_mem).2
          have hmul : (η / 2) * invLiquidityBid fB _ ≤ (η / 2) * UB :=
            mul_le_mul_of_nonneg_left himp_le (by linarith)
          simp only [reduceCtorEq, ↓reduceIte, zero_add]
          push_cast
          linarith only [htail, hstep_eq, hmul]
        · have hev_eq : ev = ⟨ev.time, .exAsk, ev.sizeOrMark⟩ := by cases ev; simp_all
          have hstep_eq : (coupledJumpStep fB fA r ρ δ η st₀ ev).jP =
              st₀.jP + (η / 2) * invLiquidityAsk fA
                (max 0 (min ev.sizeOrMark 1) * totalLiquidityAsk fA) := by
            conv_lhs => rw [hev_eq]
            simp [coupledJumpStep_exAsk]
          have himp_nn := invLiquidityAsk_nonneg fA
            (max 0 (min ev.sizeOrMark 1) * totalLiquidityAsk fA)
          have hmul : 0 ≤ (η / 2) * invLiquidityAsk fA
              (max 0 (min ev.sizeOrMark 1) * totalLiquidityAsk fA) :=
            mul_nonneg (by linarith) himp_nn
          simp only [reduceCtorEq, ↓reduceIte, zero_add]
          linarith only [htail, hstep_eq, hmul]
        · exact absurd hk (hnosell ev List.mem_cons_self)
        · have hev_eq : ev = ⟨ev.time, .stratBuy, ev.sizeOrMark⟩ := by cases ev; simp_all
          have hstep_eq : (coupledJumpStep fB fA r ρ δ η st₀ ev).jP =
              st₀.jP + (η / 2) * invLiquidityAsk fA
                (max 0 (min ev.sizeOrMark (totalLiquidityAsk fA))) := by
            conv_lhs => rw [hev_eq]
            simp [coupledJumpStep_stratBuy]
          have hmin := hbuy ev List.mem_cons_self hk
          have hmul : (η / 2) * invMin ≤
              (η / 2) * invLiquidityAsk fA (max 0 (min ev.sizeOrMark (totalLiquidityAsk fA))) :=
            mul_le_mul_of_nonneg_left hmin (by linarith)
          simp only [↓reduceIte, reduceCtorEq, zero_add]
          push_cast
          linarith only [htail, hstep_eq, hmul]
      · simp only [hev_u, ↓reduceIte, coupledInterJumpAdvance_apply]
        have hgt_rest : ∀ ev' ∈ rest, ¬ (ev'.time ≤ u) := fun ev' hev' hle' ↦
          hev_u ((List.rel_of_pairwise_cons hpair hev').trans hle')
        have hfb :
            List.filter (fun ev ↦ decide (ev.kind = CoupledJumpKind.stratBuy ∧ ev.time ≤ u))
              (ev :: rest) = [] := by
          rw [List.filter_eq_nil_iff]
          rintro e he
          simp only [decide_eq_true_eq]
          rintro ⟨_, hle⟩
          rcases List.mem_cons.mp he with rfl | her
          · exact hev_u hle
          · exact hgt_rest e her hle
        have hfe :
            List.filter (fun ev ↦ decide (ev.kind = CoupledJumpKind.exBid ∧ ev.time ≤ u))
              (ev :: rest) = [] := by
          rw [List.filter_eq_nil_iff]
          rintro e he
          simp only [decide_eq_true_eq]
          rintro ⟨_, hle⟩
          rcases List.mem_cons.mp he with rfl | her
          · exact hev_u hle
          · exact hgt_rest e her hle
        rw [hfb, hfe]
        simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, sub_zero, le_rfl]

private lemma filter_length_stratBuy_ge {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (sz : ℕ → Ω → ℝ)
    {T u : ℝ} {ω : Ω} {M Nlim : ℕ} (hu : u ≤ T) (hMN : M ≤ Nlim)
    (hact : ∀ j < M, (0 : WithTop ℝ) < τ j ω ∧ τ j ω ≤ (u : WithTop ℝ))
    (hinj : ∀ j₁ < M, ∀ j₂ < M, τ j₁ ω = τ j₂ ω → j₁ = j₂) :
    M ≤ (((List.range Nlim).filterMap fun j ↦
      match τ j ω with
      | ⊤ => none
      | (t' : ℝ) =>
        if 0 < t' ∧ t' ≤ T then some (CoupledRawEvent.mk t' .stratBuy (sz j ω)) else none).filter
        (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length := by
  let f (j : ℕ) : Option CoupledRawEvent :=
    match τ j ω with
    | ⊤ => none
    | (t' : ℝ) =>
      if 0 < t' ∧ t' ≤ T then some (CoupledRawEvent.mk t' .stratBuy (sz j ω)) else none
  let times : Finset ℝ := (Finset.range M).image (fun j ↦ (τ j ω).untopA)
  have hcard : times.card = M := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_range.mp hj₁
    have h2 := Finset.mem_range.mp hj₂
    have hne1 : τ j₁ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hact j₁ h1).2
    have hne2 : τ j₂ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hact j₂ h2).2
    apply hinj j₁ h1 j₂ h2
    cases hτ1 : τ j₁ ω with
    | top => exact absurd hτ1 hne1
    | coe r₁ =>
      cases hτ2 : τ j₂ ω with
      | top => exact absurd hτ2 hne2
      | coe r₂ =>
        have heq' : r₁ = r₂ := by
          simpa [hτ1, hτ2, WithTop.untopA_eq_untop WithTop.coe_ne_top] using heq
        rw [heq']
  have hsub : times ⊆
      ((((List.range Nlim).filterMap f).filter
        (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).map CoupledRawEvent.time).toFinset := by
    intro t ht
    rw [Finset.mem_image] at ht
    rcases ht with ⟨j, hj, rfl⟩
    have hjM := Finset.mem_range.mp hj
    have hjN : j < Nlim := hjM.trans_le hMN
    have hne : τ j ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hact j hjM).2
    cases hτj : τ j ω with
    | top => exact absurd hτj hne
    | coe r =>
      have hr_pos : 0 < r := by
        simpa [hτj, WithTop.coe_lt_coe] using (hact j hjM).1
      have hr_u : r ≤ u := by
        simpa [hτj, WithTop.coe_le_coe] using (hact j hjM).2
      have hr_T : r ≤ T := hr_u.trans hu
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
        List.mem_toFinset, List.mem_map]
      refine ⟨⟨r, .stratBuy, sz j ω⟩, List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨j,
        List.mem_range.mpr hjN, ?_⟩, ?_⟩, rfl⟩
      · simp [f, hτj, hr_pos, hr_T]
      · simp [hr_u]
  calc M = times.card := hcard.symm
    _ ≤ ((((List.range Nlim).filterMap f).filter
        (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).map CoupledRawEvent.time).toFinset.card :=
      Finset.card_le_card hsub
    _ ≤ ((((List.range Nlim).filterMap f).filter
        (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).map CoupledRawEvent.time).length :=
      List.toFinset_card_le _
    _ = (((List.range Nlim).filterMap f).filter
        (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length := List.length_map _

/-- Pathwise lower bound on the permanent jump impact `coupledStateJP`: when `γ` has no sell
impulses on `(0, T]`, `0 ≤ η`, and `M` strictly-increasing buy impulses occur in `(0, u]` (`u ≤ T`)
each inducing at least `invMin ≥ 0` ask-book displacement, `coupledStateJP` is at least
`(η / 2) * invMin * M - (η / 2) * UB * seqCountingProcess τMinus u ω`. -/
theorem coupledStateJP_ge_sub {Ω : Type*} {fB fA : ℝ → ℝ} {UB UA r ρ δ η T u invMin : ℝ}
    {e : MarketState} {τMinus τPlus : ℕ → Ω → ℝ} {markMinus markPlus : ℕ → Ω → ℝ}
    {γ : OptionUnderlyingStrategy Ω}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (hη : 0 ≤ η) (hinvMin : 0 ≤ invMin)
    (hu0 : 0 ≤ u) (huT : u ≤ T)
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω)
    (hnoSell : ∀ k ω, (T : WithTop ℝ) < γ.sellTimes k ω)
    (M : ℕ) (ω : Ω)
    (hact : ∀ j < M, (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (u : WithTop ℝ))
    (hinj : ∀ j₁ < M, ∀ j₂ < M, γ.buyTimes j₁ ω = γ.buyTimes j₂ ω → j₁ = j₂)
    (hinv_ge : ∀ j, γ.buyTimes j ω ≤ (T : WithTop ℝ) →
      invMin ≤ invLiquidityAsk fA (max 0 (min (γ.buySizes j ω) (totalLiquidityAsk fA)))) :
    (η / 2) * invMin * (M : ℝ) - (η / 2) * UB * seqCountingProcess τMinus u ω ≤
      coupledStateJP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
        h_exM h_exP h_stM h_stP u ω := by
  let st₀ : CoupledJumpState := ⟨0, e.p, e.d, e.s, 0, 0, 0, 0⟩
  let raw := coupledRawEventList τMinus τPlus markMinus markPlus γ T
    (Classical.choose (h_exM ω)) (Classical.choose (h_exP ω))
    (Classical.choose (h_stM ω)) (Classical.choose (h_stP ω)) ω
  let evs := coupledSortedEventList τMinus τPlus markMinus markPlus γ T ω
    (h_exM ω) (h_exP ω) (h_stM ω) (h_stP ω)
  have hevs_perm : evs.Perm raw := coupledSortEvents_perm raw
  have hbuy_cond : ∀ ev ∈ evs, ev.kind = .stratBuy →
      invMin ≤ invLiquidityAsk fA (max 0 (min ev.sizeOrMark (totalLiquidityAsk fA))) := by
    intro ev hev hk
    dsimp only [evs, coupledSortedEventList] at hev
    rw [mem_coupledSortEvents_iff] at hev
    dsimp only [coupledRawEventList] at hev
    simp only [List.mem_append, List.mem_filterMap, List.mem_range] at hev
    rcases hev with ((⟨k, _, hk'⟩ | ⟨l, _, hl'⟩) | ⟨k, _, hk'⟩) | ⟨j, _, hj'⟩
    · split_ifs at hk'; cases hk'; cases hk
    · split_ifs at hl'; cases hl'; cases hk
    · cases hs : γ.sellTimes k ω with
      | top => simp [hs] at hk'
      | coe t' =>
          simp only [hs] at hk'
          split_ifs at hk'; cases hk'; cases hk
    · cases hb : γ.buyTimes j ω with
      | top => simp [hb] at hj'
      | coe t' =>
          simp only [hb] at hj'
          split_ifs at hj' with hbounds
          cases hj'
          exact hinv_ge j (by rw [hb, WithTop.coe_le_coe]; exact hbounds.2)
  have hnosell_cond : ∀ ev ∈ evs, ev.kind ≠ .stratSell := by
    intro ev hev hk
    dsimp only [evs, coupledSortedEventList] at hev
    rw [mem_coupledSortEvents_iff] at hev
    dsimp only [coupledRawEventList] at hev
    simp only [List.mem_append, List.mem_filterMap, List.mem_range] at hev
    rcases hev with ((⟨k, _, hk'⟩ | ⟨l, _, hl'⟩) | ⟨k, _, hk'⟩) | ⟨j, _, hj'⟩
    · split_ifs at hk'; cases hk'; cases hk
    · split_ifs at hl'; cases hl'; cases hk
    · cases hs : γ.sellTimes k ω with
      | top => simp [hs] at hk'
      | coe t' =>
          simp only [hs] at hk'
          split_ifs at hk' with hbounds
          exact (hnoSell k ω).not_ge (by rw [hs, WithTop.coe_le_coe]; exact hbounds.2)
    · cases hb : γ.buyTimes j ω with
      | top => simp [hb] at hj'
      | coe t' =>
          simp only [hb] at hj'
          split_ifs at hj'; cases hj'; cases hk
  have hroll := coupledRollFrom_jP_ge (r := r) (ρ := ρ) (δ := δ) hbook hη evs st₀ u
    (coupledSortedEventList_pairwise _ _ _ _) hbuy_cond hnosell_cond
  have hjp_eq : coupledStateJP fB fA r ρ δ η T e τMinus τPlus markMinus markPlus γ
      h_exM h_exP h_stM h_stP u ω =
      (coupledRollFrom fB fA r ρ δ η st₀ evs u).jP := by
    simp [coupledStateJP, coupledState, hu0, st₀, evs]
  have hst0_jp : st₀.jP = 0 := rfl
  rw [hjp_eq]
  rw [hst0_jp, zero_add] at hroll
  have hbuy_len_ge : (M : ℝ) ≤
      ((evs.filter (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length : ℝ) := by
    have hperm_len :
        (evs.filter (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length =
        (raw.filter (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length :=
      (hevs_perm.filter _).length_eq
    rw [hperm_len]
    dsimp only [raw, coupledRawEventList]
    simp only [List.filter_append, List.length_append]
    have hMN : M ≤ Classical.choose (h_stP ω) := by
      by_contra! hlt
      have hgt := Classical.choose_spec (h_stP ω) (Classical.choose (h_stP ω)) le_rfl
      have hact_le := (hact (Classical.choose (h_stP ω)) hlt).2.trans (WithTop.coe_le_coe.mpr huT)
      exact hgt.not_ge hact_le
    have hge_nat := filter_length_stratBuy_ge γ.buyTimes γ.buySizes huT hMN hact hinj
    have hge_real : (M : ℝ) ≤
        ((((List.range (Classical.choose (h_stP ω))).filterMap fun j ↦
          match γ.buyTimes j ω with
          | ⊤ => none
          | (u_1 : ℝ) =>
            if 0 < u_1 ∧ u_1 ≤ T then
              some (CoupledRawEvent.mk u_1 CoupledJumpKind.stratBuy (γ.buySizes j ω))
            else none).filter
            (fun (ev : CoupledRawEvent) ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length : ℝ) := by
      exact_mod_cast hge_nat
    push_cast
    linarith
  have hex_len_le :
      ((evs.filter (fun ev ↦ ev.kind = .exBid ∧ ev.time ≤ u)).length : ℝ) ≤
      seqCountingProcess τMinus u ω := by
    have hperm_len :
        (evs.filter (fun ev ↦ ev.kind = .exBid ∧ ev.time ≤ u)).length =
        (raw.filter (fun ev ↦ ev.kind = .exBid ∧ ev.time ≤ u)).length :=
      (hevs_perm.filter _).length_eq
    rw [hperm_len]
    dsimp only [raw, coupledRawEventList]
    have hf2 : (((List.range (Classical.choose (h_exP ω))).filterMap fun l ↦
        if 0 < τPlus l ω ∧ τPlus l ω ≤ T then
          some (CoupledRawEvent.mk (τPlus l ω) CoupledJumpKind.exAsk (markPlus l ω))
        else none).filter
        (fun (ev : CoupledRawEvent) ↦ ev.kind = .exBid ∧ ev.time ≤ u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ev hev
      simp only [List.mem_filterMap, List.mem_range] at hev
      rcases hev with ⟨l, _, hl⟩
      split_ifs at hl
      cases hl
      simp
    have hf3 : (((List.range (Classical.choose (h_stM ω))).filterMap fun k ↦
        match γ.sellTimes k ω with
        | ⊤ => none
        | (u_1 : ℝ) =>
          if 0 < u_1 ∧ u_1 ≤ T then
            some (CoupledRawEvent.mk u_1 CoupledJumpKind.stratSell (γ.sellSizes k ω))
          else none).filter
        (fun (ev : CoupledRawEvent) ↦ ev.kind = .exBid ∧ ev.time ≤ u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ev hev
      simp only [List.mem_filterMap, List.mem_range] at hev
      rcases hev with ⟨k, _, hk⟩
      cases hs : γ.sellTimes k ω with
      | top => simp [hs] at hk
      | coe t' => simp only [hs] at hk; split_ifs at hk; cases hk; simp
    have hf4 : (((List.range (Classical.choose (h_stP ω))).filterMap fun j ↦
        match γ.buyTimes j ω with
        | ⊤ => none
        | (u_1 : ℝ) =>
          if 0 < u_1 ∧ u_1 ≤ T then
            some (CoupledRawEvent.mk u_1 CoupledJumpKind.stratBuy (γ.buySizes j ω))
          else none).filter
        (fun (ev : CoupledRawEvent) ↦ ev.kind = .exBid ∧ ev.time ≤ u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ev hev
      simp only [List.mem_filterMap, List.mem_range] at hev
      rcases hev with ⟨j, _, hj⟩
      cases hb : γ.buyTimes j ω with
      | top => simp [hb] at hj
      | coe t' => simp only [hb] at hj; split_ifs at hj; cases hj; simp
    simp only [List.filter_append, hf2, hf3, hf4, List.append_nil]
    have hle_real :
        ((((List.range (Classical.choose (h_exM ω))).filterMap fun k ↦
          if 0 < τMinus k ω ∧ τMinus k ω ≤ T then
            some (CoupledRawEvent.mk (τMinus k ω) .exBid (markMinus k ω))
          else none).filter (fun ev ↦ ev.kind = .exBid ∧ ev.time ≤ u)).length : ℝ) ≤
        ((((List.range (Classical.choose (h_exM ω))).filterMap fun k ↦
          if 0 < τMinus k ω ∧ τMinus k ω ≤ T then
            some (CoupledRawEvent.mk (τMinus k ω) .exBid (markMinus k ω))
          else none).filter (fun ev ↦ ev.time ≤ u)).length : ℝ) := by
      have hlen_sub : ∀ (l : List CoupledRawEvent) (p q : CoupledRawEvent → Bool),
          (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
        intro l p q hpq
        induction l with
        | nil => simp
        | cons x xs ih =>
            rw [List.filter_cons, List.filter_cons]
            cases hpx : p x <;> cases hqx : q x
            · exact ih
            · simp [Nat.le_succ_of_le ih]
            · exact absurd (hpq x hpx) (by simp [hqx])
            · simp [ih]
      exact_mod_cast hlen_sub _ _ _ (fun ev h ↦ by
        simp only [decide_eq_true_eq] at h ⊢; exact h.2)
    refine hle_real.trans ?_
    exact filter_length_real_seq_le τMinus .exBid markMinus huT (Classical.choose_spec (h_exM ω))
  have hUB_nn : 0 ≤ UB := (isRightTruncatedOrderBook_iff.mp hbook.rightTruncated).1.le
  have ht1 : (η / 2) * invMin * (M : ℝ) ≤
      (η / 2) * invMin * ((evs.filter (fun ev ↦ ev.kind = .stratBuy ∧ ev.time ≤ u)).length : ℝ) :=
    mul_le_mul_of_nonneg_left hbuy_len_ge (mul_nonneg (by linarith) hinvMin)
  have ht2 : (η / 2) * UB * ((evs.filter (fun ev ↦ ev.kind = .exBid ∧ ev.time ≤ u)).length : ℝ) ≤
      (η / 2) * UB * seqCountingProcess τMinus u ω :=
    mul_le_mul_of_nonneg_left hex_len_le (mul_nonneg (by linarith) hUB_nn)
  linarith

end CoupledTrajectoryAssembly

end Papers.arxiv_2511_02518
