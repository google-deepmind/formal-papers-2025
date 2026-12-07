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

public import Papers.arxiv_2511_02518.CoupledTrajectoryStep

/-!
# Generalized-Inverse Measurability, Explicit Event Sorting, and Step Measurability

Provides generalized-inverse order-book measurability, explicit insertion sort on `CoupledRawEvent`,
stopping-time measurability helpers, and measurability of `coupledInterJumpAdvance` and
`coupledJumpStep` for Equations (2.6)–(2.8) of Paulin Aubert, Etienne Chevalier, and Vathana Ly
Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.1.3 & §2.3).

## Main declarations

- **Generalized-inverse & continuous liquidity measurability**: `measurable_cumLiquidityBid`,
  `measurable_cumLiquidityAsk`, `measurable_invLiquidityBid`, `measurable_invLiquidityAsk`.
- **Explicit event sort**: `coupledInsertEvent`, `coupledSortEvents`, `coupledInsertEvent_perm`,
  `coupledSortEvents_perm`, `mem_coupledInsertEvent_iff`, `mem_coupledSortEvents_iff`,
  `coupledSortEvents_pairwise`.
- **Optional-event sort & step measurability**: `coupledInsertOptEvent`, `coupledSortOptEvents`,
  `coupledSortOptEvents_eq_coupledSortEvents_filterMap`, `coupledSortOptEvents_length_le_of_exact`,
  `coupledFixedRawOptList`, `coupledFixedRollSteps`, `coupledFixedRollSteps_eq_coupledRollFrom`,
  `measurable_jumpTime_of_isStochasticIntensity`, `measurable_indicator_of_isStoppingTime`,
  `measurable_withTop_toReal_on_le`, `stateToProd`, `prodToState`, `measurable_state_components`,
  `measurable_coupledInterJumpAdvance`, `measurable_coupledJumpStep_ite`.

## Source correspondence

- `\label{DEF:market_making_inverse}`, `\label{EQN:mid_price_dynamics}`,
  `\label{EQN:resilient_impact_dynamics}`, `\label{EQN:spread_dynamics}`
  (`main.tex` lines 111–129, 257–297).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section SortAndMeasurability

/-- Continuity of `cumLiquidityBid fB` implies Borel measurability. -/
theorem measurable_cumLiquidityBid {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    Measurable (cumLiquidityBid fB) :=
  (continuous_cumLiquidityBid h).measurable

/-- Continuity of `cumLiquidityAsk fA` implies Borel measurability. -/
theorem measurable_cumLiquidityAsk {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA) :
    Measurable (cumLiquidityAsk fA) :=
  (continuous_cumLiquidityAsk h).measurable

/-- Borel measurability of `invLiquidityBid fB` under `IsAdmissibleOrderBook fB fA UB UA`. -/
theorem measurable_invLiquidityBid {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) :
    Measurable (invLiquidityBid fB) := by
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hc : c < 0
  · have hpre : invLiquidityBid fB ⁻¹' Iic c = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (invLiquidityBid_nonneg fB y)
    rw [hpre]
    exact MeasurableSet.empty
  · have hc0 : 0 ≤ c := not_lt.mp hc
    have hpre : invLiquidityBid fB ⁻¹' Iic c =
        Iic 0 ∪ Ioi (cumLiquidityBid fB UB) ∪ Iic (cumLiquidityBid fB c) := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_union, mem_Ioi]
      constructor
      · intro hyc
        rcases le_or_gt y 0 with hy0 | hy0
        · exact Or.inl (Or.inl hy0)
        · rcases lt_or_ge (cumLiquidityBid fB UB) y with hyU | hyU
          · exact Or.inl (Or.inr hyU)
          · exact Or.inr ((invLiquidityBid_le_iff h.integrable hc0 hyU).mp hyc)
      · rintro ((hy0 | hyU) | hyc)
        · rwa [invLiquidityBid_of_nonpos fB hy0]
        · have hempty : {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityBid fB x} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
            intro _
            exact (cumLiquidityBid_bounds h (le_rfl : x ≤ x)).2.2.trans_lt hyU
          rw [invLiquidityBid_apply, hempty, Real.sInf_empty]
          exact hc0
        · exact invLiquidityBid_le_of_le fB hc0 hyc
    rw [hpre]
    exact (measurableSet_Iic.union measurableSet_Ioi).union measurableSet_Iic

/-- Borel measurability of `invLiquidityAsk fA` under `IsAdmissibleOrderBook fB fA UB UA`. -/
theorem measurable_invLiquidityAsk {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) :
    Measurable (invLiquidityAsk fA) := by
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hc : c < 0
  · have hpre : invLiquidityAsk fA ⁻¹' Iic c = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (invLiquidityAsk_nonneg fA y)
    rw [hpre]
    exact MeasurableSet.empty
  · have hc0 : 0 ≤ c := not_lt.mp hc
    have hpre : invLiquidityAsk fA ⁻¹' Iic c =
        Iic 0 ∪ Ioi (totalLiquidityAsk fA) ∪ Iic (cumLiquidityAsk fA c) := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_union, mem_Ioi]
      constructor
      · intro hyc
        rcases le_or_gt y 0 with hy0 | hy0
        · exact Or.inl (Or.inl hy0)
        · rcases lt_or_ge (totalLiquidityAsk fA) y with hyU | hyU
          · exact Or.inl (Or.inr hyU)
          · exact Or.inr ((invLiquidityAsk_le_iff h hc0 hyU).mp hyc)
      · rintro ((hy0 | hyU) | hle)
        · rwa [invLiquidityAsk_of_nonpos fA hy0]
        · have hempty : {x : ℝ | 0 ≤ x ∧ y ≤ cumLiquidityAsk fA x} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
            intro _
            exact (cumLiquidityAsk_le_totalLiquidityAsk h.integrable x).trans_lt hyU
          rw [invLiquidityAsk_apply, hempty, Real.sInf_empty]
          exact hc0
        · rw [invLiquidityAsk_apply]
          exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hc0, hle⟩
    rw [hpre]
    exact (measurableSet_Iic.union measurableSet_Ioi).union measurableSet_Iic

/-- Insert `ev` into a time-sorted `List CoupledRawEvent` in nondecreasing `time` order. -/
def coupledInsertEvent (ev : CoupledRawEvent) : List CoupledRawEvent → List CoupledRawEvent
  | [] => [ev]
  | hd :: tl =>
      if ev.time ≤ hd.time then ev :: hd :: tl else hd :: coupledInsertEvent ev tl

@[simp]
lemma coupledInsertEvent_nil (ev : CoupledRawEvent) :
    coupledInsertEvent ev [] = [ev] := by rfl

@[simp]
lemma coupledInsertEvent_cons (ev hd : CoupledRawEvent) (tl : List CoupledRawEvent) :
    coupledInsertEvent ev (hd :: tl) =
      if ev.time ≤ hd.time then ev :: hd :: tl else hd :: coupledInsertEvent ev tl := by rfl

/-- Explicit insertion sort on `List CoupledRawEvent` in nondecreasing order of `time`. -/
def coupledSortEvents : List CoupledRawEvent → List CoupledRawEvent
  | [] => []
  | hd :: tl => coupledInsertEvent hd (coupledSortEvents tl)

@[simp]
lemma coupledSortEvents_nil : coupledSortEvents [] = [] := by rfl

@[simp]
lemma coupledSortEvents_cons (hd : CoupledRawEvent) (tl : List CoupledRawEvent) :
    coupledSortEvents (hd :: tl) = coupledInsertEvent hd (coupledSortEvents tl) := by rfl

lemma mem_coupledInsertEvent_iff {ev x : CoupledRawEvent} {l : List CoupledRawEvent} :
    x ∈ coupledInsertEvent ev l ↔ x = ev ∨ x ∈ l := by
  induction l with
  | nil => simp [coupledInsertEvent]
  | cons hd tl ih =>
      dsimp only [coupledInsertEvent]
      split_ifs
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]; tauto

lemma mem_coupledSortEvents_iff {x : CoupledRawEvent} {l : List CoupledRawEvent} :
    x ∈ coupledSortEvents l ↔ x ∈ l := by
  induction l with
  | nil => simp [coupledSortEvents]
  | cons hd tl ih =>
      simp only [coupledSortEvents, mem_coupledInsertEvent_iff, List.mem_cons, ih]

lemma coupledInsertEvent_perm (ev : CoupledRawEvent) (l : List CoupledRawEvent) :
    (coupledInsertEvent ev l).Perm (ev :: l) := by
  induction l with
  | nil => simp [coupledInsertEvent]
  | cons hd tl ih =>
      dsimp only [coupledInsertEvent]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons hd ih).trans (List.Perm.swap ev hd tl)

lemma coupledSortEvents_perm (l : List CoupledRawEvent) :
    (coupledSortEvents l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons hd tl ih =>
      exact (coupledInsertEvent_perm hd (coupledSortEvents tl)).trans (List.Perm.cons hd ih)

private lemma coupledInsertEvent_pairwise {ev : CoupledRawEvent} {l : List CoupledRawEvent}
    (hl : List.Pairwise (fun a b ↦ a.time ≤ b.time) l) :
    List.Pairwise (fun a b ↦ a.time ≤ b.time) (coupledInsertEvent ev l) := by
  induction l with
  | nil => simp [coupledInsertEvent]
  | cons hd tl ih =>
      dsimp only [coupledInsertEvent]
      split_ifs with hle
      · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hl⟩
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact hle
        · exact hle.trans (List.rel_of_pairwise_cons hl hmem)
      · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hl.tail⟩
        rw [mem_coupledInsertEvent_iff] at hy
        rcases hy with rfl | hmem
        · exact (not_le.mp hle).le
        · exact List.rel_of_pairwise_cons hl hmem

lemma coupledSortEvents_pairwise (l : List CoupledRawEvent) :
    List.Pairwise (fun a b ↦ a.time ≤ b.time) (coupledSortEvents l) := by
  induction l with
  | nil => simp [coupledSortEvents]
  | cons hd tl ih => exact coupledInsertEvent_pairwise ih

/-- Every epoch `τ k` of an orderly jump sequence `τ` whose counting process `N` has stochastic
intensity `(ℱ, μ)` is `mΩ`-measurable (`MarketMakerProblem` makes this private; expose it here). -/
theorem measurable_jumpTime_of_isStochasticIntensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω) (k : ℕ) :
    Measurable (τ k) := by
  refine measurable_of_Iic fun s ↦ ?_
  by_cases hs : 0 ≤ s
  · have hpre : τ k ⁻¹' Iic s = {ω | (k : ℝ) + 1 ≤ N s ω} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, hN s hs ω,
        seqCountingProcess_eq_epochCount (hτ ω) s]
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le,
        add_one_le_epochCount_iff (hτ ω) k s]
    rw [hpre]
    have hNm : Measurable (N s) := (hr.stronglyAdapted_process s).measurable.mono (ℱ.le s) le_rfl
    exact measurableSet_le measurable_const hNm
  · have hpre : τ k ⁻¹' Iic s = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.mp hs).trans_le ((hτ ω).nonneg k)
    rw [hpre]
    exact MeasurableSet.empty

/-- For a `ℱ`-stopping time `τ` and `ξ` measurable w.r.t. `hτ.measurableSpace`, the active-cutoff
event `{ω | τ ω ≤ (T : WithTop ℝ)}` is `mΩ`-measurable and the truncated indicator
`Set.indicator {ω | τ ω ≤ (T : WithTop ℝ)} ξ` is `mΩ`-measurable. -/
theorem measurable_indicator_of_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {τ : Ω → WithTop ℝ} (hτ : IsStoppingTime ℱ τ)
    {ξ : Ω → ℝ} (hξ : Measurable[hτ.measurableSpace] ξ) (T : ℝ) :
    MeasurableSet[mΩ] {ω | τ ω ≤ (T : WithTop ℝ)} ∧
      Measurable[mΩ] ({ω | τ ω ≤ (T : WithTop ℝ)}.indicator ξ) := by
  have hmT : MeasurableSet[mΩ] {ω | τ ω ≤ (T : WithTop ℝ)} := ℱ.le T _ (hτ T)
  refine ⟨hmT, fun s hs ↦ ?_⟩
  by_cases hs0 : (0 : ℝ) ∈ s
  · have hpre : ({ω | τ ω ≤ (T : WithTop ℝ)}.indicator ξ) ⁻¹' s =
        (ξ ⁻¹' s ∩ {ω | τ ω ≤ (T : WithTop ℝ)}) ∪ {ω | τ ω ≤ (T : WithTop ℝ)}ᶜ := by
      ext ω
      by_cases hω : τ ω ≤ (T : WithTop ℝ)
      · simp [hω]
      · simp [hω, hs0]
    rw [hpre]
    have hmem : MeasurableSet[mΩ] (ξ ⁻¹' s ∩ {ω | τ ω ≤ (T : WithTop ℝ)}) :=
      ℱ.le T _ ((hξ hs).2 T)
    exact hmem.union hmT.compl
  · have hpre : ({ω | τ ω ≤ (T : WithTop ℝ)}.indicator ξ) ⁻¹' s =
        ξ ⁻¹' s ∩ {ω | τ ω ≤ (T : WithTop ℝ)} := by
      ext ω
      by_cases hω : τ ω ≤ (T : WithTop ℝ)
      · simp [hω]
      · simp [hω, hs0]
    rw [hpre]
    exact ℱ.le T _ ((hξ hs).2 T)

/-- Measurability on `mΩ` of `fun ω ↦ (τ ω).untopA` restricted via an `ite` on
`τ ω ≤ (T : WithTop ℝ)`. -/
theorem measurable_withTop_toReal_on_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {τ : Ω → WithTop ℝ} (hτ : IsStoppingTime ℱ τ) (T : ℝ) :
    Measurable[mΩ]
      (fun ω ↦ if τ ω ≤ (T : WithTop ℝ) then (τ ω).untopA else 0) := by
  refine measurable_of_Iic fun c ↦ ?_
  by_cases hc : 0 ≤ c
  · have hpre : (fun ω ↦ if τ ω ≤ (T : WithTop ℝ) then (τ ω).untopA else 0) ⁻¹' Iic c =
        ({ω | τ ω ≤ (T : WithTop ℝ)} ∩ {ω | τ ω ≤ ((min c T : ℝ) : WithTop ℝ)}) ∪
          {ω | τ ω ≤ (T : WithTop ℝ)}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases hω : τ ω ≤ (T : WithTop ℝ)
      · have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω
        cases ht : τ ω with
        | top => exact absurd ht hne
        | coe u =>
            simp only [ht, WithTop.coe_le_coe] at hω ⊢
            simp only [hω, ↓reduceIte, WithTop.untopA_eq_untop WithTop.coe_ne_top,
              WithTop.untop_coe, le_min_iff]
            tauto
      · simp [hω, hc]
    rw [hpre]
    exact ((ℱ.le T _ (hτ T)).inter (ℱ.le (min c T) _ (hτ (min c T)))).union
      (ℱ.le T _ (hτ T)).compl
  · have hc' : c < 0 := not_le.mp hc
    have hpre : (fun ω ↦ if τ ω ≤ (T : WithTop ℝ) then (τ ω).untopA else 0) ⁻¹' Iic c =
        {ω | τ ω ≤ (T : WithTop ℝ)} ∩ {ω | τ ω ≤ ((min c T : ℝ) : WithTop ℝ)} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hω : τ ω ≤ (T : WithTop ℝ)
      · have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω
        cases ht : τ ω with
        | top => exact absurd ht hne
        | coe u =>
            simp only [ht, WithTop.coe_le_coe] at hω ⊢
            simp only [hω, ↓reduceIte, WithTop.untopA_eq_untop WithTop.coe_ne_top,
              WithTop.untop_coe, le_min_iff]
            tauto
      · simp [hω, hc'.not_ge]
    rw [hpre]
    exact (ℱ.le T _ (hτ T)).inter (ℱ.le (min c T) _ (hτ (min c T)))

/-- Encode a `CoupledJumpState` as an 8-tuple of reals for elementary `Measurable` reasoning
without declaring orphan global `MeasurableSpace` instances. -/
def stateToProd (st : CoupledJumpState) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (st.anchorTime, st.p, st.d, st.s, st.jPlus, st.jMinus, st.jS, st.jP)

lemma measurable_state_components {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → CoupledJumpState}
    (hf : Measurable (fun ω ↦ stateToProd (f ω))) :
    Measurable (fun ω ↦ (f ω).anchorTime) ∧
    Measurable (fun ω ↦ (f ω).p) ∧
    Measurable (fun ω ↦ (f ω).d) ∧
    Measurable (fun ω ↦ (f ω).s) ∧
    Measurable (fun ω ↦ (f ω).jPlus) ∧
    Measurable (fun ω ↦ (f ω).jMinus) ∧
    Measurable (fun ω ↦ (f ω).jS) ∧
    Measurable (fun ω ↦ (f ω).jP) := by
  refine ⟨measurable_fst.comp hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_fst.comp (measurable_snd.comp hf)
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hf))
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hf)))
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp hf))))
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hf)))))
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hf))))))
  · exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hf))))))

lemma measurable_coupledInterJumpAdvance {Ω : Type*} [MeasurableSpace Ω]
    {r ρ δ : ℝ} {st : Ω → CoupledJumpState} {t : Ω → ℝ}
    (hst : Measurable (fun ω ↦ stateToProd (st ω))) (ht : Measurable t) :
    Measurable (fun ω ↦ stateToProd (coupledInterJumpAdvance r ρ δ (st ω) (t ω))) := by
  rcases measurable_state_components hst with ⟨ha, hp, hd, hs, hjp, hjm, hjs, hjP⟩
  have hdt : Measurable (fun ω ↦ t ω - (st ω).anchorTime) := ht.sub ha
  have hexp_r : Measurable (fun ω ↦ Real.exp (-r * (t ω - (st ω).anchorTime))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hdt)
  have hexp_ρ : Measurable (fun ω ↦ Real.exp (-ρ * (t ω - (st ω).anchorTime))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hdt)
  have hd' : Measurable (fun ω ↦ interJumpResilient r (st ω).d (st ω).anchorTime (t ω)) := by
    simp_rw [interJumpResilient_apply]
    exact hd.mul hexp_r
  have hp' :
      Measurable (fun ω ↦ interJumpMidPrice r (st ω).p (st ω).d (st ω).anchorTime (t ω)) := by
    simp_rw [interJumpMidPrice_apply]
    exact (hp.sub hd).add hd'
  have hs' : Measurable (fun ω ↦ interJumpSpread ρ δ (st ω).s (st ω).anchorTime (t ω)) := by
    simp_rw [interJumpSpread_apply]
    exact measurable_const.add ((hs.sub measurable_const).mul hexp_ρ)
  simp_rw [stateToProd, coupledInterJumpAdvance_apply]
  exact ht.prodMk (hp'.prodMk (hd'.prodMk (hs'.prodMk (hjp.prodMk (hjm.prodMk (hjs.prodMk hjP))))))

private lemma measurable_coupledJumpStep {Ω : Type*} [MeasurableSpace Ω]
    {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    (k : CoupledJumpKind) {st : Ω → CoupledJumpState} {timeM sizeM : Ω → ℝ}
    (hst : Measurable (fun ω ↦ stateToProd (st ω)))
    (htime : Measurable timeM) (hsize : Measurable sizeM) :
    Measurable (fun ω ↦
      stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k, sizeM ω⟩)) := by
  have hpre := measurable_coupledInterJumpAdvance (r := r) (ρ := ρ) (δ := δ) hst htime
  rcases measurable_state_components hpre with ⟨_, hpp, hdp, hsp, hjpp, hjmp, hjsp, hjPp⟩
  have hbm : Measurable (fun ω ↦ bestBid
      (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p
      (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s) := by
    simp_rw [bestBid_apply]; exact hpp.sub (hsp.div_const 2)
  have hcumB : Measurable (fun ω ↦ cumLiquidityBid fB (bestBid
      (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p
      (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s)) :=
    (measurable_cumLiquidityBid hbook.integrable).comp hbm
  have hinvB := measurable_invLiquidityBid hbook
  have hinvA := measurable_invLiquidityAsk hbook
  have hinvB0 : invLiquidityBid fB 0 = 0 := invLiquidityBid_zero fB
  have hinvA0 : invLiquidityAsk fA 0 = 0 := invLiquidityAsk_zero fA
  have hbid_imp (k' : CoupledJumpKind) (qfn : Ω → ℝ) (hmq : Measurable qfn)
      (hqfn : ∀ ω, (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).anchorTime =
        timeM ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).p =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p + (0 - qfn ω) / 2 ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).d =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).d + (1 - η) / 2 * (0 - qfn ω) ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).s =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s + qfn ω + 0 ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jPlus =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jPlus ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jMinus =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jMinus + (1 - η) / 2 * qfn ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jS =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jS + qfn ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jP =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jP - η / 2 * qfn ω) :
      Measurable (fun ω ↦
        stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩)) := by
    have hp_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p + (0 - qfn ω) / 2 :=
      hpp.add ((hmq.const_sub 0).div_const 2)
    have hd_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).d + (1 - η) / 2 * (0 - qfn ω) :=
      hdp.add ((hmq.const_sub 0).const_mul ((1 - η) / 2))
    have hs_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s + qfn ω + 0 :=
      (hsp.add hmq).add_const 0
    have hjm_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jMinus + (1 - η) / 2 * qfn ω :=
      hjmp.add (hmq.const_mul ((1 - η) / 2))
    have hjs_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jS + qfn ω := hjsp.add hmq
    have hjP_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jP - η / 2 * qfn ω :=
      hjPp.sub (hmq.const_mul (η / 2))
    have hEq : (fun ω ↦
        stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩)) =
        fun ω ↦ (timeM ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p + (0 - qfn ω) / 2,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).d + (1 - η) / 2 * (0 - qfn ω),
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s + qfn ω + 0,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jPlus,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jMinus + (1 - η) / 2 * qfn ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jS + qfn ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jP - η / 2 * qfn ω) := by
      funext ω
      rcases hqfn ω with ⟨ha, hp, hd, hs, hjp, hjm, hjs, hjP⟩
      simp [stateToProd, ha, hp, hd, hs, hjp, hjm, hjs, hjP]
    rw [hEq]
    exact htime.prodMk (hp_j.prodMk (hd_j.prodMk (hs_j.prodMk
      (hjpp.prodMk (hjm_j.prodMk (hjs_j.prodMk hjP_j))))))
  have hask_imp (k' : CoupledJumpKind) (qfn : Ω → ℝ) (hmq : Measurable qfn)
      (hqfn : ∀ ω, (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).anchorTime =
        timeM ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).p =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p + (qfn ω - 0) / 2 ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).d =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).d + (1 - η) / 2 * (qfn ω - 0) ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).s =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s + 0 + qfn ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jPlus =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jPlus + (1 - η) / 2 * qfn ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jMinus =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jMinus ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jS =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jS + qfn ω ∧
        (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩).jP =
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jP + η / 2 * qfn ω) :
      Measurable (fun ω ↦
        stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩)) := by
    have hp_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p + (qfn ω - 0) / 2 :=
      hpp.add ((hmq.sub_const 0).div_const 2)
    have hd_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).d + (1 - η) / 2 * (qfn ω - 0) :=
      hdp.add ((hmq.sub_const 0).const_mul ((1 - η) / 2))
    have hs_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s + 0 + qfn ω :=
      (hsp.add_const 0).add hmq
    have hjp_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jPlus + (1 - η) / 2 * qfn ω :=
      hjpp.add (hmq.const_mul ((1 - η) / 2))
    have hjs_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jS + qfn ω := hjsp.add hmq
    have hjP_j : Measurable fun ω ↦
        (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jP + η / 2 * qfn ω :=
      hjPp.add (hmq.const_mul (η / 2))
    have hEq : (fun ω ↦
        stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) ⟨timeM ω, k', sizeM ω⟩)) =
        fun ω ↦ (timeM ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).p + (qfn ω - 0) / 2,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).d + (1 - η) / 2 * (qfn ω - 0),
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).s + 0 + qfn ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jPlus + (1 - η) / 2 * qfn ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jMinus,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jS + qfn ω,
          (coupledInterJumpAdvance r ρ δ (st ω) (timeM ω)).jP + η / 2 * qfn ω) := by
      funext ω
      rcases hqfn ω with ⟨ha, hp, hd, hs, hjp, hjm, hjs, hjP⟩
      simp [stateToProd, ha, hp, hd, hs, hjp, hjm, hjs, hjP]
    rw [hEq]
    exact htime.prodMk (hp_j.prodMk (hd_j.prodMk (hs_j.prodMk
      (hjp_j.prodMk (hjmp.prodMk (hjs_j.prodMk hjP_j))))))
  cases k with
  | exBid =>
      refine hbid_imp .exBid _
        (hinvB.comp (((measurable_const (a := (0 : ℝ))).max
          (hsize.min (measurable_const (a := (1 : ℝ))))).mul hcumB)) fun ω ↦ ?_
      simp only [coupledJumpStep_exBid, jumpMidPrice_apply, jumpResilient_apply, jumpSpread_apply,
        hinvA0, bestBid_apply]
      refine ⟨trivial, rfl, rfl, by dsimp; ring, trivial, rfl, rfl, rfl⟩
  | stratSell =>
      refine hbid_imp .stratSell _
        (hinvB.comp ((measurable_const (a := (0 : ℝ))).max (hsize.min hcumB))) fun ω ↦ ?_
      simp only [coupledJumpStep_stratSell, jumpMidPrice_apply, jumpResilient_apply,
        jumpSpread_apply, hinvA0, bestBid_apply]
      refine ⟨trivial, rfl, rfl, by dsimp; ring, trivial, rfl, rfl, rfl⟩
  | exAsk =>
      refine hask_imp .exAsk _ (hinvA.comp
        (((measurable_const (a := (0 : ℝ))).max
          (hsize.min (measurable_const (a := (1 : ℝ))))).mul
          (measurable_const (a := totalLiquidityAsk fA)))) fun ω ↦ ?_
      simp only [coupledJumpStep_exAsk, jumpMidPrice_apply, jumpResilient_apply, jumpSpread_apply,
        hinvB0]
      refine ⟨trivial, rfl, rfl, by dsimp; ring, rfl, trivial, rfl, rfl⟩
  | stratBuy =>
      refine hask_imp .stratBuy _ (hinvA.comp ((measurable_const (a := (0 : ℝ))).max
        (hsize.min (measurable_const (a := totalLiquidityAsk fA))))) fun ω ↦ ?_
      simp only [coupledJumpStep_stratBuy, jumpMidPrice_apply, jumpResilient_apply,
        jumpSpread_apply, hinvB0]
      refine ⟨trivial, rfl, rfl, by dsimp; ring, rfl, trivial, rfl, rfl⟩

lemma measurable_coupledJumpStep_ite {Ω : Type*} [MeasurableSpace Ω]
    {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA)
    {st : Ω → CoupledJumpState} {ev : Ω → CoupledRawEvent}
    (hst : Measurable (fun ω ↦ stateToProd (st ω)))
    (htime : Measurable (fun ω ↦ (ev ω).time))
    (hsize : Measurable (fun ω ↦ (ev ω).sizeOrMark))
    (hkind : ∀ k : CoupledJumpKind, MeasurableSet {ω | (ev ω).kind = k}) :
    Measurable (fun ω ↦ stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) (ev ω))) := by
  let g (k : CoupledJumpKind) (ω : Ω) :=
    stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) ⟨(ev ω).time, k, (ev ω).sizeOrMark⟩)
  have hg (k : CoupledJumpKind) : Measurable (g k) :=
    measurable_coupledJumpStep hbook k hst htime hsize
  have hEq : (fun ω ↦ stateToProd (coupledJumpStep fB fA r ρ δ η (st ω) (ev ω))) =
      fun ω ↦
        if (ev ω).kind = .exBid then g .exBid ω else
        if (ev ω).kind = .exAsk then g .exAsk ω else
        if (ev ω).kind = .stratSell then g .stratSell ω else g .stratBuy ω := by
    funext ω
    cases hev : ev ω with
    | mk t k m =>
        cases k <;> simp [g, hev]
  rw [hEq]
  exact (hg .exBid).ite (hkind .exBid)
    ((hg .exAsk).ite (hkind .exAsk) ((hg .stratSell).ite (hkind .stratSell) (hg .stratBuy)))

/-- Insert an `Option CoupledRawEvent` into a fixed-length sorted `List CoupledRawEvent`
(only inserting `some ev` when `ev` is present). -/
def coupledInsertOptEvent (oev : Option CoupledRawEvent) (l : List CoupledRawEvent) :
    List CoupledRawEvent :=
  match oev with
  | none => l
  | some ev => coupledInsertEvent ev l

@[simp]
lemma coupledInsertOptEvent_none (l : List CoupledRawEvent) :
    coupledInsertOptEvent none l = l := by rfl

@[simp]
lemma coupledInsertOptEvent_some (ev : CoupledRawEvent) (l : List CoupledRawEvent) :
    coupledInsertOptEvent (some ev) l = coupledInsertEvent ev l := by rfl

/-- Explicit sort of a list of optional events, matching `coupledSortEvents (l.filterMap id)`. -/
def coupledSortOptEvents : List (Option CoupledRawEvent) → List CoupledRawEvent
  | [] => []
  | oev :: rest => coupledInsertOptEvent oev (coupledSortOptEvents rest)

@[simp]
lemma coupledSortOptEvents_nil : coupledSortOptEvents [] = [] := by rfl

@[simp]
lemma coupledSortOptEvents_cons (oev : Option CoupledRawEvent)
    (rest : List (Option CoupledRawEvent)) :
    coupledSortOptEvents (oev :: rest) =
      coupledInsertOptEvent oev (coupledSortOptEvents rest) := by rfl

lemma coupledSortOptEvents_eq_coupledSortEvents_filterMap (l : List (Option CoupledRawEvent)) :
    coupledSortOptEvents l = coupledSortEvents (l.filterMap id) := by
  induction l with
  | nil => rfl
  | cons oev rest ih =>
      cases oev with
      | none =>
          simp only [coupledSortOptEvents, coupledInsertOptEvent, List.filterMap_cons, id_eq]
          exact ih
      | some ev =>
          simp only [coupledSortOptEvents, coupledInsertOptEvent, List.filterMap_cons, id_eq,
            coupledSortEvents]
          exact congrArg (coupledInsertEvent ev) ih

/-- Fixed-length `Option CoupledRawEvent` list built from indices `< M` of all four event streams.
-/
def coupledFixedRawOptList {Ω : Type*} (τMinus τPlus : ℕ → Ω → ℝ)
    (markMinus markPlus : ℕ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω)
    (T : ℝ) (M : ℕ) (ω : Ω) : List (Option CoupledRawEvent) :=
  ((List.range M).map fun k ↦
    if 0 < τMinus k ω ∧ τMinus k ω ≤ T then some ⟨τMinus k ω, .exBid, markMinus k ω⟩ else none) ++
  ((List.range M).map fun l ↦
    if 0 < τPlus l ω ∧ τPlus l ω ≤ T then some ⟨τPlus l ω, .exAsk, markPlus l ω⟩ else none) ++
  ((List.range M).map fun k ↦
    if (0 : WithTop ℝ) < γ.sellTimes k ω ∧ γ.sellTimes k ω ≤ (T : WithTop ℝ) then
      some ⟨(γ.sellTimes k ω).untopA, .stratSell, γ.sellSizes k ω⟩
    else none) ++
  ((List.range M).map fun j ↦
    if (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (T : WithTop ℝ) then
      some ⟨(γ.buyTimes j ω).untopA, .stratBuy, γ.buySizes j ω⟩
    else none)

/-- Pointwise evaluation of `coupledFixedRawOptList`. -/
theorem coupledFixedRawOptList_apply {Ω : Type*} (τMinus τPlus : ℕ → Ω → ℝ)
    (markMinus markPlus : ℕ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω)
    (T : ℝ) (M : ℕ) (ω : Ω) :
    coupledFixedRawOptList τMinus τPlus markMinus markPlus γ T M ω =
      ((List.range M).map fun k ↦
        if 0 < τMinus k ω ∧ τMinus k ω ≤ T then some ⟨τMinus k ω, .exBid, markMinus k ω⟩
        else none) ++
      ((List.range M).map fun l ↦
        if 0 < τPlus l ω ∧ τPlus l ω ≤ T then some ⟨τPlus l ω, .exAsk, markPlus l ω⟩
        else none) ++
      ((List.range M).map fun k ↦
        if (0 : WithTop ℝ) < γ.sellTimes k ω ∧ γ.sellTimes k ω ≤ (T : WithTop ℝ) then
          some ⟨(γ.sellTimes k ω).untopA, .stratSell, γ.sellSizes k ω⟩
        else none) ++
      ((List.range M).map fun j ↦
        if (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (T : WithTop ℝ) then
          some ⟨(γ.buyTimes j ω).untopA, .stratBuy, γ.buySizes j ω⟩
        else none) := by rfl

private lemma filterMap_id_map {α β : Type*} (l : List α) (f : α → Option β) :
    (l.map f).filterMap id = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.filterMap_cons, id_eq]
      cases h : f a
      · exact ih
      · exact congrArg (_ :: ·) ih

private lemma filterMap_congr_fn {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filterMap_cons]
      rw [h a List.mem_cons_self]
      cases g a
      · exact ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
      · exact congrArg (_ :: ·) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma opt_withTop_filter_elem (τ : WithTop ℝ) (k : CoupledJumpKind) (s T : ℝ) :
    (if (0 : WithTop ℝ) < τ ∧ τ ≤ (T : WithTop ℝ) then
        some (CoupledRawEvent.mk τ.untopA k s) else none) =
      match τ with
      | ⊤ => none
      | (v : ℝ) => if 0 < v ∧ v ≤ T then some (CoupledRawEvent.mk v k s) else none := by
  cases τ with
  | top =>
      have hlt : ¬ ((⊤ : WithTop ℝ) ≤ (T : WithTop ℝ)) := not_le_of_gt (WithTop.coe_lt_top T)
      simp [hlt]
  | coe v =>
      change (if (0 : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) ≤ (T : WithTop ℝ) then
          some (CoupledRawEvent.mk (v : WithTop ℝ).untopA k s) else none) =
        if 0 < v ∧ v ≤ T then some (CoupledRawEvent.mk v k s) else none
      have hlt : ((0 : WithTop ℝ) < (v : WithTop ℝ)) = (0 < v) := by
        rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
      have hle : ((v : WithTop ℝ) ≤ (T : WithTop ℝ)) = (v ≤ T) := by rw [WithTop.coe_le_coe]
      simp_rw [hlt, hle]
      split_ifs
      · simp [WithTop.untopA_eq_untop WithTop.coe_ne_top]
      · rfl

lemma coupledFixedRawOptList_filterMap_id {Ω : Type*} (τMinus τPlus : ℕ → Ω → ℝ)
    (markMinus markPlus : ℕ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω)
    (T : ℝ) (M : ℕ) (ω : Ω) :
    (coupledFixedRawOptList τMinus τPlus markMinus markPlus γ T M ω).filterMap id =
      ((List.range M).filterMap fun k ↦
        if 0 < τMinus k ω ∧ τMinus k ω ≤ T then some ⟨τMinus k ω, .exBid, markMinus k ω⟩
        else none) ++
      ((List.range M).filterMap fun l ↦
        if 0 < τPlus l ω ∧ τPlus l ω ≤ T then some ⟨τPlus l ω, .exAsk, markPlus l ω⟩
        else none) ++
      ((List.range M).filterMap fun k ↦
        match γ.sellTimes k ω with
        | ⊤ => none
        | (v : ℝ) => if 0 < v ∧ v ≤ T then some ⟨v, .stratSell, γ.sellSizes k ω⟩ else none) ++
      ((List.range M).filterMap fun j ↦
        match γ.buyTimes j ω with
        | ⊤ => none
        | (v : ℝ) => if 0 < v ∧ v ≤ T then some ⟨v, .stratBuy, γ.buySizes j ω⟩ else none) := by
  dsimp only [coupledFixedRawOptList]
  simp only [List.filterMap_append, filterMap_id_map]
  have hS := filterMap_congr_fn (l := List.range M) fun k _ ↦
    opt_withTop_filter_elem (γ.sellTimes k ω) .stratSell (γ.sellSizes k ω) T
  have hB := filterMap_congr_fn (l := List.range M) fun j _ ↦
    opt_withTop_filter_elem (γ.buyTimes j ω) .stratBuy (γ.buySizes j ω) T
  change _ ++ _ ++ List.filterMap _ (List.range M) ++ List.filterMap _ (List.range M) = _
  rw [hS, hB]
  rfl

end SortAndMeasurability

end Papers.arxiv_2511_02518
