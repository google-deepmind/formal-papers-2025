module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canchen Jiang, Ariel Liebman, Bo Jie, Hao
   Wang, "Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of
   Electric Vehicles Under Uncertainties", arXiv:2502.09290, https://arxiv.org/abs/2502.09290,
   DOI: https://doi.org/10.1016/j.renene.2025.122668. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09290.ValueStackingModel

/-!
# V2X Value-Stacking MIQP Optimization Problem (`S1`)

Lean 4 formalization of Section 4.3 ("Value-Stacking Rolling Horizon Optimization Problem" `S1`,
lines 473–496) of Canchen Jiang, Ariel Liebman, Bo Jie, and Hao Wang, *Dynamic Rolling Horizon
Optimization for Network-Constrained V2X Value Stacking of Electric Vehicles Under Uncertainties*
(`main.tex`, `arXiv:2502.09290v2`), building on the Section 4.1
value-stacking model in `Papers/arxiv-2502.09290/ValueStackingModel.lean`.

## Main declarations

- **MIQP `S1` feasibility and objectives**:
  `Papers.arxiv_2502_09290.IsVSFeasible`, `Papers.arxiv_2502_09290.IsVSCoupledFeasible`,
  `Papers.arxiv_2502_09290.slotCostTOU`, `Papers.arxiv_2502_09290.horizonCostTOU`,
  `Papers.arxiv_2502_09290.horizonCostTPT`.
- **Continuity, closedness, compactness, and global attainment**:
  `Papers.arxiv_2502_09290.continuous_slotCostTOU`,
  `Papers.arxiv_2502_09290.continuous_horizonCostTOU`,
  `Papers.arxiv_2502_09290.continuous_horizonCostTPT`,
  `Papers.arxiv_2502_09290.isClosed_vsFeasible`,
  `Papers.arxiv_2502_09290.isClosed_vsCoupledFeasible`,
  `Papers.arxiv_2502_09290.isCompact_vsFeasible`,
  `Papers.arxiv_2502_09290.isCompact_vsCoupledFeasible`,
  `Papers.arxiv_2502_09290.exists_isMinOn_horizonCostTOU`,
  `Papers.arxiv_2502_09290.exists_isMinOn_horizonCostTPT`,
  `Papers.arxiv_2502_09290.exists_isMinOn_coupled_horizonCostTOU`,
  `Papers.arxiv_2502_09290.exists_isMinOn_coupled_horizonCostTPT`.
- **Fixed-binary slice convexity**:
  `Papers.arxiv_2502_09290.convex_vsFeasible_slice`,
  `Papers.arxiv_2502_09290.convexOn_horizonCostTOU`,
  `Papers.arxiv_2502_09290.convexOn_horizonCostTPT`,
  `Papers.arxiv_2502_09290.convexOn_horizonCostTOU_slice`,
  `Papers.arxiv_2502_09290.convexOn_horizonCostTPT_slice`.
- **Sharpness, separation, and non-vacuity witnesses**:
  `Papers.arxiv_2502_09290.exists_conditional_not_bigM_of_smallM`,
  `Papers.arxiv_2502_09290.bigM_boundary_dual_yBin_witness`,
  `Papers.arxiv_2502_09290.v2b_decoupled_in_S1_witness`,
  `Papers.arxiv_2502_09290.exists_vsFeasible_witness`.

## Source correspondence

Corresponds to Section 4.3 (`S1`, lines 473–496) of `main.tex`
(`arXiv:2502.09290v2`); see `README.md#formalization-notes` for details on the Section 4.1 and
Section 4.3 formalization notes:
- Full constraint system `eq1`–`eq24`, `eq26`, and substation voltage anchoring:
  `Papers.arxiv_2502_09290.IsVSFeasible`.
- Priority-coupled feasible set combining `S1` with the Section 4.1.1 (line 389) V2B law:
  `Papers.arxiv_2502_09290.IsVSCoupledFeasible`.
- Rolling-horizon TOU and TPT objectives:
  `Papers.arxiv_2502_09290.slotCostTOU`, `Papers.arxiv_2502_09290.horizonCostTOU`,
  `Papers.arxiv_2502_09290.horizonCostTPT`.
- Existence of global MIQP optima via Weierstrass extreme value theorem and convexity of
  fixed-binary continuous subproblems: `Papers.arxiv_2502_09290.exists_isMinOn_horizonCostTOU`,
  `Papers.arxiv_2502_09290.exists_isMinOn_horizonCostTPT`,
  `Papers.arxiv_2502_09290.convex_vsFeasible_slice`,
  `Papers.arxiv_2502_09290.convexOn_horizonCostTOU_slice`,
  `Papers.arxiv_2502_09290.convexOn_horizonCostTPT_slice`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ### Full value-stacking MIQP `S1`, compactness, attainment, and slice convexity -/

section OptimizationS1

variable {I N H : ℕ}

/-- Full feasibility predicate for the value-stacking MIQP `S1` (`eq1`–`eq24`, `eq26`, and
substation voltage anchoring). -/
def IsVSFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsCommunityFeasible S.comm X.comm ∧
  IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
  IsSubstationAnchored S.feeder X.feeder ∧
  (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
  (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
  (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
  (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧
  (∀ t, etMarketBalance X t) ∧
  IsBigMV2XBalance S X

lemma isVSFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsVSFeasible S X =
      (IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧
      (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
      (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧
      (∀ t, etMarketBalance X t) ∧ IsBigMV2XBalance S X) := rfl

@[simp, grind =]
lemma isVSFeasible_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsVSFeasible S X ↔
      IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧
      (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
      (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧
      (∀ t, etMarketBalance X t) ∧ IsBigMV2XBalance S X := Iff.rfl

section FeasibilityProjections
variable {S : StackingParams I N H} {X : StackingVars I N H}

lemma IsVSFeasible.community (h : IsVSFeasible S X) : IsCommunityFeasible S.comm X.comm := h.1
lemma IsVSFeasible.feeder (h : IsVSFeasible S X) :
    IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx := h.2.1
lemma IsVSFeasible.substationAnchored (h : IsVSFeasible S X) :
    IsSubstationAnchored S.feeder X.feeder := h.2.2.1
lemma IsVSFeasible.v2b_bounds (h : IsVSFeasible S X) (i : Fin I) (t : Fin H) :
    0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i := h.2.2.2.1 i t
lemma IsVSFeasible.v2g_bounds (h : IsVSFeasible S X) (i : Fin I) (t : Fin H) :
    0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i := h.2.2.2.2.1 i t
lemma IsVSFeasible.ets_bounds (h : IsVSFeasible S X) (i : Fin I) (t : Fin H) :
    0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i := h.2.2.2.2.2.1 i t
lemma IsVSFeasible.etb_bounds (h : IsVSFeasible S X) (i : Fin I) (t : Fin H) :
    0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i := h.2.2.2.2.2.2.1 i t
lemma IsVSFeasible.et_balance (h : IsVSFeasible S X) (t : Fin H) :
    etMarketBalance X t := h.2.2.2.2.2.2.2.1 t
lemma IsVSFeasible.bigM_balance (h : IsVSFeasible S X) :
    IsBigMV2XBalance S X := h.2.2.2.2.2.2.2.2
lemma IsVSFeasible.conditional_balance (h : IsVSFeasible S X) :
    IsConditionalV2XBalance X := isBigMV2XBalance_implies_isConditionalV2XBalance h.bigM_balance

end FeasibilityProjections

/-- Repaired feasibility predicate combining `IsVSFeasible S X` with the V2B priority allocation
law `IsV2BPriorityCoupled S X` from line 389. -/
def IsVSCoupledFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsVSFeasible S X ∧ IsV2BPriorityCoupled S X

lemma isVSCoupledFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsVSCoupledFeasible S X = (IsVSFeasible S X ∧ IsV2BPriorityCoupled S X) := rfl

@[simp, grind =]
lemma isVSCoupledFeasible_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsVSCoupledFeasible S X ↔ IsVSFeasible S X ∧ IsV2BPriorityCoupled S X := Iff.rfl

/-- Per-slot TOU value-stacking objective cost `\mathbf{C}_{\mathrm{grid}}^t +
\mathbf{C}_{\mathrm{battery}}^t + \mathbf{C}_{\mathrm{AC}}^t - \mathbf{R}_{\mathrm{V2G}}^t`. -/
def slotCostTOU (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) : ℝ :=
  gridCostAtTOU S.comm X.comm t + batteryDegradationCostAt S.comm X.comm t +
  discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t

lemma slotCostTOU_def (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) :
    slotCostTOU S X t = gridCostAtTOU S.comm X.comm t + batteryDegradationCostAt S.comm X.comm t +
      discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t := rfl

@[simp, grind =]
lemma slotCostTOU_apply (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) :
    slotCostTOU S X t = gridCostAtTOU S.comm X.comm t + batteryDegradationCostAt S.comm X.comm t +
      discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t := rfl

/-- Total horizon TOU value-stacking objective cost `\mathbf{C}_{\mathrm{total}}` in `S1`. -/
def horizonCostTOU (S : StackingParams I N H) (X : StackingVars I N H) : ℝ :=
  ∑ t : Fin H, slotCostTOU S X t

lemma horizonCostTOU_def (S : StackingParams I N H) (X : StackingVars I N H) :
    horizonCostTOU S X = ∑ t : Fin H, slotCostTOU S X t := rfl

@[simp, grind =]
lemma horizonCostTOU_apply (S : StackingParams I N H) (X : StackingVars I N H) :
    horizonCostTOU S X = ∑ t : Fin H, slotCostTOU S X t := rfl

/-- Total horizon TPT value-stacking objective cost, pairing the horizon-wide two-part tariff bill
`totalGridCostTPT S.comm X.comm` with battery degradation, thermal discomfort, and V2G revenue. -/
noncomputable def horizonCostTPT [Nonempty (Fin H)]
    (S : StackingParams I N H) (X : StackingVars I N H) : ℝ :=
  totalGridCostTPT S.comm X.comm +
    ∑ t : Fin H, (batteryDegradationCostAt S.comm X.comm t +
      discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t)

lemma horizonCostTPT_def [Nonempty (Fin H)]
    (S : StackingParams I N H) (X : StackingVars I N H) :
    horizonCostTPT S X = totalGridCostTPT S.comm X.comm +
      ∑ t : Fin H, (batteryDegradationCostAt S.comm X.comm t +
        discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t) := rfl

@[simp, grind =]
lemma horizonCostTPT_apply [Nonempty (Fin H)]
    (S : StackingParams I N H) (X : StackingVars I N H) :
    horizonCostTPT S X = totalGridCostTPT S.comm X.comm +
      ∑ t : Fin H, (batteryDegradationCostAt S.comm X.comm t +
        discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t) := rfl

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α] {s : Finset β}
    (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs fun b ↦ f b x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have heq : (fun x ↦ (s.cons a ha).sup' ⟨a, Finset.mem_cons_self a s⟩ fun b ↦ f b x) =
        fun x ↦ max (f a x) (s.sup' hs fun b ↦ f b x) := by
      ext x; exact Finset.sup'_cons hs (fun b ↦ f b x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_degrad_discomfort_v2g (S : StackingParams I N H) (t : Fin H) :
    Continuous fun X : StackingVars I N H ↦
      batteryDegradationCostAt S.comm X.comm t +
        discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t := by
  simp only [batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply]
  have hbat : Continuous fun X : StackingVars I N H ↦ S.comm.alphaB *
      ∑ u : Fin N, ((X.comm.pEVd u t * S.comm.dt) ^ 2 + (X.comm.pEVc u t * S.comm.dt) ^ 2) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun u _ ↦ by fun_prop)
  have hdisc : Continuous fun X : StackingVars I N H ↦
      ∑ i : Fin I, S.comm.betaAC i * (X.comm.tInB i t - S.comm.prefTemp i) ^ 2 :=
    continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop
  have hv2g : Continuous fun X : StackingVars I N H ↦
      ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt :=
    continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop
  exact (hbat.add hdisc).sub hv2g

/-- Continuity of the per-slot TOU objective `slotCostTOU S · t` on `StackingVars I N H`. -/
theorem continuous_slotCostTOU (S : StackingParams I N H) (t : Fin H) :
    Continuous fun X : StackingVars I N H ↦ slotCostTOU S X t := by
  have hgrid : Continuous fun X : StackingVars I N H ↦ gridCostAtTOU S.comm X.comm t := by
    simp only [gridCostAtTOU_apply]
    exact continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop
  have heq : (fun X : StackingVars I N H ↦ slotCostTOU S X t) = fun X ↦
      gridCostAtTOU S.comm X.comm t +
        (batteryDegradationCostAt S.comm X.comm t + discomfortCostAt S.comm X.comm t -
          v2gRevenueAt S X t) := by
    ext X; simp only [slotCostTOU_apply]; ring
  rw [heq]
  exact hgrid.add (continuous_degrad_discomfort_v2g S t)

/-- Continuity of the total horizon TOU objective `horizonCostTOU S` on `StackingVars I N H`. -/
theorem continuous_horizonCostTOU (S : StackingParams I N H) :
    Continuous (horizonCostTOU S) := by
  have hdef : horizonCostTOU S = fun X ↦ ∑ t : Fin H, slotCostTOU S X t :=
    funext (horizonCostTOU_apply S)
  rw [hdef]
  exact continuous_finsetSum Finset.univ fun t _ ↦ continuous_slotCostTOU S t

/-- Continuity of the total horizon TPT objective `horizonCostTPT S` on `StackingVars I N H`. -/
theorem continuous_horizonCostTPT [Nonempty (Fin H)] (S : StackingParams I N H) :
    Continuous (horizonCostTPT S) := by
  have hdef : horizonCostTPT S = fun X ↦ totalGridCostTPT S.comm X.comm +
      ∑ t : Fin H, (batteryDegradationCostAt S.comm X.comm t +
        discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t) :=
    funext (horizonCostTPT_apply S)
  rw [hdef]; simp only [totalGridCostTPT_apply]
  have henergy : Continuous fun X : StackingVars I N H ↦
      S.comm.tptEnergyPrice * (∑ t : Fin H, ∑ i : Fin I, X.comm.pGrid i t * S.comm.dt) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun t _ ↦
      continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)
  have hpeak : Continuous fun X : StackingVars I N H ↦ S.comm.tptPeakPrice *
      (Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, X.comm.pGrid i t) :=
    continuous_const.mul (continuous_finset_sup' Finset.univ_nonempty fun t _ ↦
      continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)
  have hrest : Continuous fun X : StackingVars I N H ↦ ∑ t : Fin H,
      (batteryDegradationCostAt S.comm X.comm t + discomfortCostAt S.comm X.comm t -
        v2gRevenueAt S X t) :=
    continuous_finsetSum Finset.univ fun t _ ↦ continuous_degrad_discomfort_v2g S t
  exact (henergy.add hpeak).add hrest

private lemma isClosed_forall {α ι : Type*} [TopologicalSpace α] (P : ι → α → Prop)
    (hP : ∀ i, IsClosed {x : α | P i x}) : IsClosed {x : α | ∀ i, P i x} := by
  simpa [Set.ofPred_forall] using isClosed_iInter hP

private lemma isClosed_forall₂ {α ι₁ ι₂ : Type*} [TopologicalSpace α] (P : ι₁ → ι₂ → α → Prop)
    (hP : ∀ i j, IsClosed {x : α | P i j x}) : IsClosed {x : α | ∀ i j, P i j x} :=
  isClosed_forall _ fun i ↦ isClosed_forall _ fun j ↦ hP i j

private lemma isClosed_Icc_map {α : Type*} [TopologicalSpace α] {f lo hi : α → ℝ}
    (hf : Continuous f) (hlo : Continuous lo) (hhi : Continuous hi) :
    IsClosed {x : α | lo x ≤ f x ∧ f x ≤ hi x} :=
  (isClosed_le hlo hf).inter (isClosed_le hf hhi)

private lemma isClosed_binary {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : IsClosed {x : α | Optimization.IsBinary (f x)} := by
  simp only [Optimization.isBinary_iff]
  exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)

private lemma continuous_evSocPrev (S : StackingParams I N H) (u : Fin N) (t : Fin H) :
    Continuous fun X : StackingVars I N H ↦ evSocPrev S.comm X.comm u t := by
  simp only [evSocPrev_apply]
  split_ifs
  · exact continuous_const
  · fun_prop

private lemma continuous_hvacRcStep (S : StackingParams I N H) (i : Fin I) (t : Fin H) :
    Continuous fun X : StackingVars I N H ↦
      hvacRcStep S.comm i t (tempPrev S.comm X.comm i t) (X.comm.pAC i t) := by
  have hprev : Continuous fun X : StackingVars I N H ↦ tempPrev S.comm X.comm i t := by
    simp only [tempPrev_apply]
    split_ifs
    · exact continuous_const
    · fun_prop
  simp only [hvacRcStep_apply, Dynamics.rcStep_apply]
  fun_prop

private lemma isClosed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma isClosed_communityFeasible (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsCommunityFeasible S.comm X.comm} := by
  simp only [isCommunityFeasible_iff]
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · refine isClosed_forall₂ _ fun u t ↦ ?_
    by_cases hpark : IsParked S.comm u t
    · simp only [hpark, true_imp_iff]
      refine isClosed_eq (by fun_prop) (((continuous_evSocPrev S u t).add ?_).sub ?_) <;> fun_prop
    · simp only [hpark, false_imp_iff]
      exact isClosed_univ
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall _ fun u ↦ isClosed_eq (by fun_prop) continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun u t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun u t ↦ isClosed_Icc_map (by fun_prop) continuous_const (by fun_prop)) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun u t ↦ isClosed_Icc_map (by fun_prop) continuous_const (by fun_prop)) ?_
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · refine isClosed_forall₂ _ fun u t ↦ ?_
    exact isClosed_binary (f := fun X : StackingVars I N H ↦ X.comm.xBin u t) (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · refine isClosed_forall₂ _ fun u t ↦ ?_
    by_cases hpark : IsParked S.comm u t
    · simp only [hpark, not_true_eq_false, false_imp_iff]
      exact isClosed_univ
    · simp only [hpark, not_false_eq_true, true_imp_iff]
      exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop)
      (continuous_finsetSum (evSet S.comm i) fun u _ ↦ by fun_prop)) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) (continuous_hvacRcStep S i t)) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦ isClosed_le continuous_const (by fun_prop)) ?_
  exact isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) (by fun_prop)

private lemma isClosed_distFlowFeeder (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx} := by
  simp only [isDistFlowFeeder_iff]
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) (by fun_prop)) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun k t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) (by fun_prop)) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun k t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact isClosed_forall₂ _ fun k t ↦
    isClosed_Icc_map (by fun_prop) continuous_const continuous_const

private lemma isClosed_bigMV2XBalance (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsBigMV2XBalance S X} := by
  simp only [isBigMV2XBalance_iff]
  refine isClosed_forall₂ _ fun i t ↦ ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_binary (f := fun X : StackingVars I N H ↦ X.yBin i t) (by fun_prop)) ?_
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le continuous_const (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le continuous_const (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le continuous_const (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_le continuous_const (by fun_prop)
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- Closedness of the `S1` MIQP feasible set `{X | IsVSFeasible S X}` for every parameter choice
`S : StackingParams I N H`. -/
theorem isClosed_vsFeasible (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsVSFeasible S X} := by
  simp only [isVSFeasible_iff, isSubstationAnchored_iff, etMarketBalance_iff]
  refine isClosed_and (α := StackingVars I N H) (isClosed_communityFeasible S) ?_
  refine isClosed_and (α := StackingVars I N H) (isClosed_distFlowFeeder S) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall _ fun t ↦ isClosed_eq (by fun_prop) continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H)
    (isClosed_forall₂ _ fun i t ↦
      isClosed_Icc_map (by fun_prop) continuous_const continuous_const) ?_
  refine isClosed_and (α := StackingVars I N H) ?_ ?_
  · exact isClosed_forall _ fun t ↦
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)
        (continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)
  exact isClosed_bigMV2XBalance S

/-- Closedness of the V2B-coupled feasible set `{X | IsVSCoupledFeasible S X}` under physical
parameters `IsPhysicalStackingParams S`. -/
theorem isClosed_vsCoupledFeasible {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) :
    IsClosed {X : StackingVars I N H | IsVSCoupledFeasible S X} := by
  have heq : {X : StackingVars I N H | IsVSCoupledFeasible S X} =
      {X : StackingVars I N H | IsVSFeasible S X} ∩
        {X : StackingVars I N H | ∀ i : Fin I, ∀ t : Fin H,
          X.pV2B i t = min (S.maxV2B i) (min (max (X.comm.pEVEx i t) 0)
            (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t))} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isVSCoupledFeasible_iff,
      isV2BPriorityCoupled_iff]
    exact ⟨fun ⟨hvs, hc⟩ ↦ ⟨hvs, fun i t ↦ (hc i t).trans
      (v2bPriorityTarget_eq_min_max (hS.maxV2B_nonneg i) (hvs.community.pv_balance i t))⟩,
      fun ⟨hvs, hm⟩ ↦ ⟨hvs, fun i t ↦ (hm i t).trans
        (v2bPriorityTarget_eq_min_max (hS.maxV2B_nonneg i) (hvs.community.pv_balance i t)).symm⟩⟩
  rw [heq]
  refine (isClosed_vsFeasible S).inter (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) ?_)
  exact continuous_const.min (((continuous_apply t |>.comp (continuous_apply i |>.comp
    continuous_pEVEx)).max continuous_const).min (by fun_prop))

private lemma isCompact_matBox {A B : Type*} (R : ℝ) :
    IsCompact (Set.pi Set.univ fun _ : A ↦ Set.pi Set.univ fun _ : B ↦ Set.Icc (-R) R) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma mem_matBox_of_abs_le {A B : Type*} {R : ℝ} {f : A → B → ℝ}
    (hf : ∀ a b, |f a b| ≤ R) :
    f ∈ Set.pi Set.univ fun _ : A ↦ Set.pi Set.univ fun _ : B ↦ Set.Icc (-R) R :=
  fun a _ b _ ↦ abs_le.mp (hf a b)

private noncomputable def evTerm (S : StackingParams I N H) (u : Fin N) : ℝ :=
  S.comm.maxCharge u + S.comm.maxDischarge u + |S.comm.minSoc u| + |S.comm.maxSoc u|

private noncomputable def commTerm (S : StackingParams I N H) (i : Fin I) : ℝ :=
  |S.comm.minAC i| + |S.comm.maxAC i| + |S.comm.minTemp i| + |S.comm.maxTemp i| +
    S.comm.maxGrid i + S.maxV2B i + S.maxV2G i + S.maxETs i + S.maxETb i +
    ∑ t : Fin H, (S.comm.maxRenew i t + S.comm.bdLoad i t)

private noncomputable def feedTerm (S : StackingParams I N H) (k : Fin (I + 1)) : ℝ :=
  |S.feeder.minP k| + |S.feeder.maxP k| + |S.feeder.minQ k| + |S.feeder.maxQ k| +
    |S.feeder.minV k| + |S.feeder.maxV k|

private noncomputable def vsRadius (S : StackingParams I N H) : ℝ :=
  1 + (∑ u : Fin N, evTerm S u) + (∑ i : Fin I, commTerm S i) + (∑ k : Fin (I + 1), feedTerm S k)

private lemma evTerm_nonneg {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (u : Fin N) : 0 ≤ evTerm S u := by
  have := hS.comm_physical.maxCharge_nonneg u
  have := hS.comm_physical.maxDischarge_nonneg u
  dsimp [evTerm]; positivity

private lemma commTerm_nonneg {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (i : Fin I) : 0 ≤ commTerm S i := by
  have := hS.comm_physical.maxGrid_nonneg i
  have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
  have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i
  have ht : 0 ≤ ∑ t : Fin H, (S.comm.maxRenew i t + S.comm.bdLoad i t) :=
    Finset.sum_nonneg fun t _ ↦
      add_nonneg (hS.comm_physical.maxRenew_nonneg i t) (hS.comm_physical.bdLoad_nonneg i t)
  dsimp [commTerm]; positivity

private lemma feedTerm_nonneg (S : StackingParams I N H) (k : Fin (I + 1)) :
    0 ≤ feedTerm S k := by dsimp [feedTerm]; positivity

private lemma abs_le_of_Icc {x lo hi R : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hR : |lo| + |hi| ≤ R) :
    |x| ≤ R :=
  (abs_le.mpr ⟨by linarith [neg_abs_le lo, abs_nonneg hi],
    by linarith [le_abs_self hi, abs_nonneg lo]⟩).trans hR

private lemma abs_le_of_nonneg_le {x hi R : ℝ} (h : 0 ≤ x ∧ x ≤ hi) (hR : hi ≤ R) :
    |x| ≤ R := by rw [abs_of_nonneg h.1]; exact h.2.trans hR

private lemma abs_le_vsRadius_of_feasible {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) {X : StackingVars I N H} (hX : IsVSFeasible S X) :
    (∀ u t, |X.comm.pEVc u t| ≤ vsRadius S) ∧ (∀ u t, |X.comm.pEVd u t| ≤ vsRadius S) ∧
    (∀ u t, |X.comm.bEV u t| ≤ vsRadius S) ∧ (∀ u t, |X.comm.xBin u t| ≤ vsRadius S) ∧
    (∀ i t, |X.comm.pEVEx i t| ≤ vsRadius S) ∧ (∀ i t, |X.comm.pAC i t| ≤ vsRadius S) ∧
    (∀ i t, |X.comm.tInB i t| ≤ vsRadius S) ∧ (∀ i t, |X.comm.pRenew i t| ≤ vsRadius S) ∧
    (∀ i t, |X.comm.pGrid i t| ≤ vsRadius S) ∧ (∀ i t, |X.comm.pRcEx i t| ≤ vsRadius S) ∧
    (∀ k t, |X.feeder.pFlow k t| ≤ vsRadius S) ∧ (∀ k t, |X.feeder.qFlow k t| ≤ vsRadius S) ∧
    (∀ k t, |X.feeder.voltage k t| ≤ vsRadius S) ∧ (∀ i t, |X.pV2B i t| ≤ vsRadius S) ∧
    (∀ i t, |X.pV2G i t| ≤ vsRadius S) ∧ (∀ i t, |X.pETs i t| ≤ vsRadius S) ∧
    (∀ i t, |X.pETb i t| ≤ vsRadius S) ∧ (∀ i t, |X.yBin i t| ≤ vsRadius S) := by
  have hP := hS.comm_physical; have hC := hX.community; have hF := hX.feeder
  have hev_sum : 0 ≤ ∑ u : Fin N, evTerm S u :=
    Finset.sum_nonneg fun u _ ↦ evTerm_nonneg hS u
  have hcomm_sum : 0 ≤ ∑ i : Fin I, commTerm S i :=
    Finset.sum_nonneg fun i _ ↦ commTerm_nonneg hS i
  have hfeed_sum : 0 ≤ ∑ k : Fin (I + 1), feedTerm S k :=
    Finset.sum_nonneg fun k _ ↦ feedTerm_nonneg S k
  have h1_le : (1 : ℝ) ≤ vsRadius S := by dsimp [vsRadius]; linarith
  have hev_le : ∀ u, evTerm S u ≤ ∑ v : Fin N, evTerm S v := fun u ↦
    Finset.single_le_sum (fun v _ ↦ evTerm_nonneg hS v) (Finset.mem_univ u)
  have hcomm_le : ∀ i, commTerm S i ≤ ∑ j : Fin I, commTerm S j := fun i ↦
    Finset.single_le_sum (fun j _ ↦ commTerm_nonneg hS j) (Finset.mem_univ i)
  have hfeed_le : ∀ k, feedTerm S k ≤ ∑ j : Fin (I + 1), feedTerm S j := fun k ↦
    Finset.single_le_sum (fun j _ ↦ feedTerm_nonneg S j) (Finset.mem_univ k)
  have hpEVc : ∀ u t, |X.comm.pEVc u t| ≤ S.comm.maxCharge u := fun u t ↦ by
    obtain ⟨h0, h1⟩ := hC.ev_charge_bounds u t
    rw [abs_of_nonneg h0]
    exact h1.trans (mul_le_of_le_one_right (hP.maxCharge_nonneg u)
      (sub_le_self 1 (hC.xBin_isBinary u t).nonneg))
  have hpEVd : ∀ u t, |X.comm.pEVd u t| ≤ S.comm.maxDischarge u := fun u t ↦ by
    obtain ⟨h0, h1⟩ := hC.ev_discharge_bounds u t
    rw [abs_of_nonneg h0]
    exact h1.trans (mul_le_of_le_one_right (hP.maxDischarge_nonneg u)
      (hC.xBin_isBinary u t).le_one)
  have hpEVEx_le : ∀ i t, |X.comm.pEVEx i t| ≤ ∑ u : Fin N, evTerm S u := fun i t ↦ by
    rw [hC.ev_export_eq i t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun u ↦ evTerm_nonneg hS u))
    have hc := hpEVc u t; have hd := hpEVd u t
    have habs : |X.comm.pEVd u t - X.comm.pEVc u t| ≤ |X.comm.pEVd u t| + |X.comm.pEVc u t| :=
      abs_sub _ _
    dsimp [evTerm]; linarith [abs_nonneg (S.comm.minSoc u), abs_nonneg (S.comm.maxSoc u)]
  have hslot_le : ∀ i t, S.comm.maxRenew i t + S.comm.bdLoad i t ≤
      ∑ s : Fin H, (S.comm.maxRenew i s + S.comm.bdLoad i s) := fun i t ↦
    Finset.single_le_sum (fun s _ ↦ add_nonneg (hP.maxRenew_nonneg i s) (hP.bdLoad_nonneg i s))
      (Finset.mem_univ t)
  have ht_nn : ∀ i, 0 ≤ ∑ t : Fin H, (S.comm.maxRenew i t + S.comm.bdLoad i t) := fun i ↦
    Finset.sum_nonneg fun t _ ↦ add_nonneg (hP.maxRenew_nonneg i t) (hP.bdLoad_nonneg i t)
  have hcomm_to_R : ∀ i x, x ≤ commTerm S i → x ≤ vsRadius S := fun i x hx ↦ by
    have := hcomm_le i; dsimp [vsRadius]; linarith
  have hev_to_R : ∀ u x, x ≤ evTerm S u → x ≤ vsRadius S := fun u x hx ↦ by
    have := hev_le u; dsimp [vsRadius]; linarith
  have hfeed_to_R : ∀ k x, x ≤ feedTerm S k → x ≤ vsRadius S := fun k x hx ↦ by
    have := hfeed_le k; dsimp [vsRadius]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u t; refine (hpEVc u t).trans (hev_to_R u _ ?_)
    have := hP.maxDischarge_nonneg u; dsimp [evTerm]; linarith [abs_nonneg (S.comm.minSoc u),
      abs_nonneg (S.comm.maxSoc u)]
  · intro u t; refine (hpEVd u t).trans (hev_to_R u _ ?_)
    have := hP.maxCharge_nonneg u; dsimp [evTerm]; linarith [abs_nonneg (S.comm.minSoc u),
      abs_nonneg (S.comm.maxSoc u)]
  · intro u t; refine abs_le_of_Icc (hC.ev_soc_bounds u t) (hev_to_R u _ ?_)
    have := hP.maxCharge_nonneg u; have := hP.maxDischarge_nonneg u
    dsimp [evTerm]; linarith
  · intro u t; have hb := hC.xBin_isBinary u t
    exact (abs_le.mpr ⟨by linarith [hb.nonneg], hb.le_one⟩).trans h1_le
  · intro i t; have := hpEVEx_le i t; dsimp [vsRadius]; linarith
  · intro i t; refine abs_le_of_Icc (hC.ac_bounds i t) (hcomm_to_R i _ ?_)
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
    have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i; have := ht_nn i
    dsimp [commTerm]; linarith [abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t; refine abs_le_of_Icc (hC.temp_bounds i t) (hcomm_to_R i _ ?_)
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
    have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i; have := ht_nn i
    dsimp [commTerm]; linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i)]
  · intro i t; refine abs_le_of_nonneg_le (hC.renew_bounds i t) (hcomm_to_R i _ ?_)
    have := hslot_le i t; have := hP.bdLoad_nonneg i t; have := hP.maxGrid_nonneg i
    have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i; have := hS.maxETs_nonneg i
    have := hS.maxETb_nonneg i; dsimp [commTerm]
    linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i),
      abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t; refine abs_le_of_nonneg_le (hC.grid_bounds i t) (hcomm_to_R i _ ?_)
    have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i; have := hS.maxETs_nonneg i
    have := hS.maxETb_nonneg i; have := ht_nn i; dsimp [commTerm]
    linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i),
      abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t
    rw [hC.rc_export_eq i t]
    obtain ⟨h0r, h1r⟩ := hC.renew_bounds i t
    have habsA : |X.comm.pAC i t| ≤ |S.comm.minAC i| + |S.comm.maxAC i| :=
      abs_le_of_Icc (hC.ac_bounds i t) le_rfl
    have habs_rc : |X.comm.pEVEx i t - (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)| ≤
        |X.comm.pEVEx i t| + S.comm.bdLoad i t + |X.comm.pAC i t| + X.comm.pRenew i t := by
      have h1 := abs_sub (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
      have h2 := abs_sub (S.comm.bdLoad i t + X.comm.pAC i t) (X.comm.pRenew i t)
      have h3 := abs_add_le (S.comm.bdLoad i t) (X.comm.pAC i t)
      rw [abs_of_nonneg h0r] at h2
      rw [abs_of_nonneg (hP.bdLoad_nonneg i t)] at h3
      linarith
    have := hpEVEx_le i t; have := hslot_le i t; have := hcomm_le i
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
    have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i
    dsimp [vsRadius, commTerm] at *
    linarith [abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro k t; refine abs_le_of_Icc (hF.pFlow_bounds k t) (hfeed_to_R k _ ?_)
    dsimp [feedTerm]; linarith [abs_nonneg (S.feeder.minQ k), abs_nonneg (S.feeder.maxQ k),
      abs_nonneg (S.feeder.minV k), abs_nonneg (S.feeder.maxV k)]
  · intro k t; refine abs_le_of_Icc (hF.qFlow_bounds k t) (hfeed_to_R k _ ?_)
    dsimp [feedTerm]; linarith [abs_nonneg (S.feeder.minP k), abs_nonneg (S.feeder.maxP k),
      abs_nonneg (S.feeder.minV k), abs_nonneg (S.feeder.maxV k)]
  · intro k t; refine abs_le_of_Icc (hF.voltage_bounds k t) (hfeed_to_R k _ ?_)
    dsimp [feedTerm]; linarith [abs_nonneg (S.feeder.minP k), abs_nonneg (S.feeder.maxP k),
      abs_nonneg (S.feeder.minQ k), abs_nonneg (S.feeder.maxQ k)]
  · intro i t; refine abs_le_of_nonneg_le (hX.v2b_bounds i t) (hcomm_to_R i _ ?_)
    have := hP.maxGrid_nonneg i; have := hS.maxV2G_nonneg i; have := hS.maxETs_nonneg i
    have := hS.maxETb_nonneg i; have := ht_nn i; dsimp [commTerm]
    linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i),
      abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t; refine abs_le_of_nonneg_le (hX.v2g_bounds i t) (hcomm_to_R i _ ?_)
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxETs_nonneg i
    have := hS.maxETb_nonneg i; have := ht_nn i; dsimp [commTerm]
    linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i),
      abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t; refine abs_le_of_nonneg_le (hX.ets_bounds i t) (hcomm_to_R i _ ?_)
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
    have := hS.maxETb_nonneg i; have := ht_nn i; dsimp [commTerm]
    linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i),
      abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t; refine abs_le_of_nonneg_le (hX.etb_bounds i t) (hcomm_to_R i _ ?_)
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
    have := hS.maxETs_nonneg i; have := ht_nn i; dsimp [commTerm]
    linarith [abs_nonneg (S.comm.minAC i), abs_nonneg (S.comm.maxAC i),
      abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  · intro i t; have hb := (hX.bigM_balance i t).1
    exact (abs_le.mpr ⟨by linarith [hb.nonneg], hb.le_one⟩).trans h1_le

/-- Compactness of the `S1` MIQP feasible set `{X | IsVSFeasible S X}` under physical parameters
`IsPhysicalStackingParams S`. -/
theorem isCompact_vsFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsVSFeasible S X} := by
  let R : ℝ := vsRadius S
  let boxN : Set (Fin N → Fin H → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  let boxI : Set (Fin I → Fin H → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  let boxI1 : Set (Fin (I + 1) → Fin H → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  let Kcoords : Set (StackingVarsCoords I N H) :=
    (boxN ×ˢ boxN ×ˢ boxN ×ˢ boxN) ×ˢ
    (boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI) ×ˢ
    (boxI1 ×ˢ boxI1 ×ˢ boxI1) ×ˢ
    (boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI)
  have hKcoords : IsCompact Kcoords :=
    ((isCompact_matBox R).prod ((isCompact_matBox R).prod
      ((isCompact_matBox R).prod (isCompact_matBox R)))).prod
    (((isCompact_matBox R).prod ((isCompact_matBox R).prod ((isCompact_matBox R).prod
      ((isCompact_matBox R).prod ((isCompact_matBox R).prod (isCompact_matBox R)))))).prod
    (((isCompact_matBox R).prod ((isCompact_matBox R).prod (isCompact_matBox R))).prod
    ((isCompact_matBox R).prod ((isCompact_matBox R).prod ((isCompact_matBox R).prod
      ((isCompact_matBox R).prod (isCompact_matBox R)))))))
  have hKpre : IsCompact ((stackingVarsHomeomorph I N H) ⁻¹' Kcoords) :=
    (stackingVarsHomeomorph I N H).isCompact_preimage.mpr hKcoords
  have hsub : {X : StackingVars I N H | IsVSFeasible S X} ⊆
      (stackingVarsHomeomorph I N H) ⁻¹' Kcoords := by
    intro X hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
      abs_le_vsRadius_of_feasible hS hX
    rw [Set.mem_preimage, stackingVarsHomeomorph_apply]
    refine ⟨⟨mem_matBox_of_abs_le h1, mem_matBox_of_abs_le h2,
        mem_matBox_of_abs_le h3, mem_matBox_of_abs_le h4⟩,
      ⟨mem_matBox_of_abs_le h5, mem_matBox_of_abs_le h6, mem_matBox_of_abs_le h7,
        mem_matBox_of_abs_le h8, mem_matBox_of_abs_le h9, mem_matBox_of_abs_le h10⟩,
      ⟨mem_matBox_of_abs_le h11, mem_matBox_of_abs_le h12, mem_matBox_of_abs_le h13⟩,
      ⟨mem_matBox_of_abs_le h14, mem_matBox_of_abs_le h15, mem_matBox_of_abs_le h16,
        mem_matBox_of_abs_le h17, mem_matBox_of_abs_le h18⟩⟩
  exact hKpre.of_isClosed_subset (isClosed_vsFeasible S) hsub

/-- Compactness of `{X | IsVSCoupledFeasible S X}` under `IsPhysicalStackingParams S`. -/
theorem isCompact_vsCoupledFeasible {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsVSCoupledFeasible S X} :=
  (isCompact_vsFeasible hS).of_isClosed_subset (isClosed_vsCoupledFeasible hS) fun _ h ↦ h.1

/-- Global MIQP minimum attainment for the TOU value-stacking problem `S1`. -/
theorem exists_isMinOn_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S)
    (hne : {X : StackingVars I N H | IsVSFeasible S X}.Nonempty) :
    ∃ X : StackingVars I N H,
      IsVSFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsVSFeasible S X} X :=
  (isCompact_vsFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global MIQP minimum attainment for the TPT value-stacking problem `S1`. -/
theorem exists_isMinOn_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S)
    (hne : {X : StackingVars I N H | IsVSFeasible S X}.Nonempty) :
    ∃ X : StackingVars I N H,
      IsVSFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsVSFeasible S X} X :=
  (isCompact_vsFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

/-- Global minimum attainment on `{X | IsVSCoupledFeasible S X}` for the TOU objective. -/
theorem exists_isMinOn_coupled_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S)
    (hne : {X : StackingVars I N H | IsVSCoupledFeasible S X}.Nonempty) :
    ∃ X : StackingVars I N H,
      IsVSCoupledFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsVSCoupledFeasible S X} X :=
  (isCompact_vsCoupledFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global minimum attainment on `{X | IsVSCoupledFeasible S X}` for the TPT objective. -/
theorem exists_isMinOn_coupled_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S)
    (hne : {X : StackingVars I N H | IsVSCoupledFeasible S X}.Nonempty) :
    ∃ X : StackingVars I N H,
      IsVSCoupledFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsVSCoupledFeasible S X} X :=
  (isCompact_vsCoupledFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

private lemma convex_Icc_comb {lo hi x₁ x₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h₁ : lo ≤ x₁ ∧ x₁ ≤ hi) (h₂ : lo ≤ x₂ ∧ x₂ ≤ hi) :
    lo ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi :=
  ⟨by linarith [mul_le_mul_of_nonneg_left h₁.1 ha, mul_le_mul_of_nonneg_left h₂.1 hb,
        show a * lo + b * lo = lo by linear_combination lo * hab],
   by linarith [mul_le_mul_of_nonneg_left h₁.2 ha, mul_le_mul_of_nonneg_left h₂.2 hb,
        show a * hi + b * hi = hi by linear_combination hi * hab]⟩

private lemma convex_eq_comb {c x₁ x₂ a b : ℝ} (hab : a + b = 1)
    (h₁ : x₁ = c) (h₂ : x₂ = c) : a * x₁ + b * x₂ = c := by
  rw [h₁, h₂]; linear_combination c * hab

/-- Convexity of the `S1` continuous feasible set on any fixed-binary slice `(x₀, y₀)`. -/
theorem convex_vsFeasible_slice (S : StackingParams I N H)
    (x₀ : Fin N → Fin H → ℝ) (y₀ : Fin I → Fin H → ℝ) :
    Convex ℝ {X : StackingVars I N H | IsVSFeasible S X ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀} := by
  rintro X₁ ⟨hvs₁, hx₁, hy₁⟩ X₂ ⟨hvs₂, hx₂, hy₂⟩ a b ha hb hab
  have hC₁ := hvs₁.community; have hC₂ := hvs₂.community
  have hF₁ := hvs₁.feeder; have hF₂ := hvs₂.feeder
  have hS₁ := hvs₁.substationAnchored; have hS₂ := hvs₂.substationAnchored
  have hM₁ := hvs₁.bigM_balance; have hM₂ := hvs₂.bigM_balance
  have hxcomb : a • X₁.comm.xBin + b • X₂.comm.xBin = x₀ := by
    ext u t; exact convex_eq_comb hab (congrArg (fun f ↦ f u t) hx₁)
      (congrArg (fun f ↦ f u t) hx₂)
  have hycomb : a • X₁.yBin + b • X₂.yBin = y₀ := by
    ext i t; exact convex_eq_comb hab (congrArg (fun f ↦ f i t) hy₁)
      (congrArg (fun f ↦ f i t) hy₂)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hxcomb, hycomb⟩
  · simp only [isCommunityFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u t hpark
      have hs₁ := hC₁.ev_soc_step hpark; have hs₂ := hC₂.ev_soc_step hpark
      simp only [add_pEVc, add_pEVd, add_bEV, smul_pEVc, smul_pEVd, smul_bEV,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, evSocPrev_apply] at hs₁ hs₂ ⊢
      by_cases ht0 : t = S.comm.arrivalSlot u ∨ t.val = 0
      · simp only [dite_eq_left ht0] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]; ring_nf; linear_combination S.comm.initSoc u * hab
      · simp only [dite_eq_right ht0] at hs₁ hs₂ ⊢
        rw [hs₁, hs₂]; ring
    · intro u
      simp only [add_bEV, smul_bEV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact convex_eq_comb hab (hC₁.ev_soc_departure u) (hC₂.ev_soc_departure u)
    · intro u t; exact convex_Icc_comb ha hb hab (hC₁.ev_soc_bounds u t) (hC₂.ev_soc_bounds u t)
    · intro u t
      obtain ⟨hl₁, hu₁⟩ := hC₁.ev_charge_bounds u t
      obtain ⟨hl₂, hu₂⟩ := hC₂.ev_charge_bounds u t
      have hxlin : (a • X₁ + b • X₂).comm.xBin u t = x₀ u t :=
        congrArg (fun f ↦ f u t) hxcomb
      rw [hx₁] at hu₁; rw [hx₂] at hu₂
      simp only [add_pEVc, smul_pEVc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxlin]
      exact convex_Icc_comb ha hb hab ⟨hl₁, hu₁⟩ ⟨hl₂, hu₂⟩
    · intro u t
      obtain ⟨hl₁, hu₁⟩ := hC₁.ev_discharge_bounds u t
      obtain ⟨hl₂, hu₂⟩ := hC₂.ev_discharge_bounds u t
      have hxlin : (a • X₁ + b • X₂).comm.xBin u t = x₀ u t :=
        congrArg (fun f ↦ f u t) hxcomb
      rw [hx₁] at hu₁; rw [hx₂] at hu₂
      simp only [add_pEVd, smul_pEVd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxlin]
      exact convex_Icc_comb ha hb hab ⟨hl₁, hu₁⟩ ⟨hl₂, hu₂⟩
    · intro u t
      have hxlin : (a • X₁ + b • X₂).comm.xBin u t = x₀ u t := congrArg (fun f ↦ f u t) hxcomb
      rw [hxlin, ← hx₁]; exact hC₁.xBin_isBinary u t
    · intro u t hnp
      obtain ⟨hc₁, hd₁⟩ := hC₁.unparked_zero hnp
      obtain ⟨hc₂, hd₂⟩ := hC₂.unparked_zero hnp
      simp [hc₁, hc₂, hd₁, hd₂]
    · intro i t
      have he₁ := hC₁.ev_export_eq i t; have he₂ := hC₂.ev_export_eq i t
      simp only [add_pEVEx, add_pEVd, add_pEVc, smul_pEVEx, smul_pEVd, smul_pEVc,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [he₁, he₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; ring
    · intro i t
      have hh₁ := hC₁.hvac_step i t; have hh₂ := hC₂.hvac_step i t
      simp only [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply] at hh₁ hh₂ ⊢
      simp only [add_tInB, add_pAC, smul_tInB, smul_pAC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ht0 : t.val = 0
      · simp only [dite_eq_left ht0] at hh₁ hh₂ ⊢
        rw [hh₁, hh₂]
        linear_combination ((1 / (S.comm.capAC i * S.comm.resAC i)) * S.comm.outTemp i t +
          (1 - 1 / (S.comm.capAC i * S.comm.resAC i)) * S.comm.initTemp i) * hab
      · simp only [dite_eq_right ht0] at hh₁ hh₂ ⊢
        rw [hh₁, hh₂]
        linear_combination ((1 / (S.comm.capAC i * S.comm.resAC i)) * S.comm.outTemp i t) * hab
    · intro i t; exact convex_Icc_comb ha hb hab (hC₁.ac_bounds i t) (hC₂.ac_bounds i t)
    · intro i t; exact convex_Icc_comb ha hb hab (hC₁.temp_bounds i t) (hC₂.temp_bounds i t)
    · intro i t; exact convex_Icc_comb ha hb hab (hC₁.renew_bounds i t) (hC₂.renew_bounds i t)
    · intro i t; exact convex_Icc_comb ha hb hab (hC₁.grid_bounds i t) (hC₂.grid_bounds i t)
    · intro i t
      have hp₁ := hC₁.pv_balance i t; have hp₂ := hC₂.pv_balance i t
      simp only [add_pAC, add_pRenew, smul_pAC, smul_pRenew,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hbd : a * S.comm.bdLoad i t + b * S.comm.bdLoad i t = S.comm.bdLoad i t :=
        convex_eq_comb hab rfl rfl
      linarith [mul_nonneg ha hp₁, mul_nonneg hb hp₂]
    · intro i t
      have hr₁ := hC₁.rc_export_eq i t; have hr₂ := hC₂.rc_export_eq i t
      simp only [add_pRcEx, add_pEVEx, add_pAC, add_pRenew, smul_pRcEx, smul_pEVEx,
        smul_pAC, smul_pRenew, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hr₁, hr₂]; linear_combination (-S.comm.bdLoad i t) * hab
  · simp only [isDistFlowFeeder_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t
      have hp₁ := hF₁.pFlow_succ i t; have hp₂ := hF₂.pFlow_succ i t
      simp only [add_pFlow, add_pRcEx, smul_pFlow, smul_pRcEx, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hp₁, hp₂]; ring
    · intro k t; exact convex_Icc_comb ha hb hab (hF₁.pFlow_bounds k t) (hF₂.pFlow_bounds k t)
    · intro i t
      have hq₁ := hF₁.qFlow_succ i t; have hq₂ := hF₂.qFlow_succ i t
      simp only [add_qFlow, smul_qFlow, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hq₁, hq₂]; linear_combination (-S.feeder.qLoad i t) * hab
    · intro k t; exact convex_Icc_comb ha hb hab (hF₁.qFlow_bounds k t) (hF₂.qFlow_bounds k t)
    · intro i t
      have hv₁ := hF₁.voltage_succ i t; have hv₂ := hF₂.voltage_succ i t
      simp only [add_voltage, add_pFlow, add_qFlow, smul_voltage, smul_pFlow, smul_qFlow,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hv₁, hv₂]; ring
    · intro k t; exact convex_Icc_comb ha hb hab (hF₁.voltage_bounds k t) (hF₂.voltage_bounds k t)
  · intro t
    simp only [add_voltage, smul_voltage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_eq_comb hab (hS₁ t) (hS₂ t)
  · intro i t; exact convex_Icc_comb ha hb hab (hvs₁.v2b_bounds i t) (hvs₂.v2b_bounds i t)
  · intro i t; exact convex_Icc_comb ha hb hab (hvs₁.v2g_bounds i t) (hvs₂.v2g_bounds i t)
  · intro i t; exact convex_Icc_comb ha hb hab (hvs₁.ets_bounds i t) (hvs₂.ets_bounds i t)
  · intro i t; exact convex_Icc_comb ha hb hab (hvs₁.etb_bounds i t) (hvs₂.etb_bounds i t)
  · intro t
    have hb₁ := hvs₁.et_balance t; have hb₂ := hvs₂.et_balance t
    simp only [etMarketBalance_iff, add_pETs, add_pETb, smul_pETs, smul_pETb,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb₁ hb₂ ⊢
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb₁, hb₂]
  · intro i t
    obtain ⟨hb₁, h1l₁, h1u₁, h2l₁, h2u₁, h3l₁, h3u₁, h4l₁, h4u₁⟩ := hM₁ i t
    obtain ⟨hb₂, h1l₂, h1u₂, h2l₂, h2u₂, h3l₂, h3u₂, h4l₂, h4u₂⟩ := hM₂ i t
    have hylin : (a • X₁ + b • X₂).yBin i t = y₀ i t := congrArg (fun f ↦ f i t) hycomb
    have hy₁_at : X₁.yBin i t = y₀ i t := congrArg (fun f ↦ f i t) hy₁
    have hy₂_at : X₂.yBin i t = y₀ i t := congrArg (fun f ↦ f i t) hy₂
    rw [hy₁_at] at h1u₁ h2u₁ h3u₁ h4u₁; rw [hy₂_at] at h1u₂ h2u₂ h3u₂ h4u₂
    simp only [add_pV2G, add_pETs, add_pRcEx, add_pGrid, add_pETb,
      smul_pV2G, smul_pETs, smul_pRcEx, smul_pGrid, smul_pETb,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hylin]
    refine ⟨by rw [← hy₁_at]; exact hb₁, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {t : Set E} (ht : Convex ℝ t) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ t (f i)) :
    ConvexOn ℝ t (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) ht
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_finset_sup' {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (hs : s.Nonempty) {t : Set E} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ t (f i)) :
    ConvexOn ℝ t (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have heq : (fun x ↦ (s.cons a ha).sup' ⟨a, Finset.mem_cons_self a s⟩ fun i ↦ f i x) =
        (f a) ⊔ (fun x ↦ s.sup' hs fun i ↦ f i x) := by
      ext x; exact Finset.sup'_cons hs (fun i ↦ f i x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private noncomputable def stackingProj (f : StackingVars I N H → ℝ)
    (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ c X, f (c • X) = c * f X) :
    StackingVars I N H →ₗ[ℝ] ℝ where
  toFun := f
  map_add' := hadd
  map_smul' := hsmul

private lemma convexOn_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ L :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [map_add, map_smul, smul_eq_mul]⟩

private lemma convexOn_sub_sq_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : ConvexOn ℝ Set.univ fun x ↦ (L x - c) ^ 2 := by
  have hshift : ConvexOn ℝ Set.univ (fun r : ℝ ↦ (r - c) ^ 2) := by
    simpa [Function.comp_def, sub_eq_neg_add] using
      (even_two.convexOn_pow : ConvexOn ℝ Set.univ fun r : ℝ ↦ r ^ 2).translate_right (-c)
  simpa [Function.comp_def] using hshift.comp_linearMap L

private lemma convexOn_slot_degrad_discomfort_v2g {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (t : Fin H) :
    ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
      batteryDegradationCostAt S.comm X.comm t + discomfortCostAt S.comm X.comm t -
        v2gRevenueAt S X t := by
  have hbat : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
      batteryDegradationCostAt S.comm X.comm t := by
    simp only [batteryDegradationCostAt_apply]
    have hsum : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ ∑ u : Fin N,
        ((X.comm.pEVd u t * S.comm.dt) ^ 2 + (X.comm.pEVc u t * S.comm.dt) ^ 2) := by
      refine convexOn_finset_sum Finset.univ convex_univ fun u _ ↦ ?_
      have hd : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
          (X.comm.pEVd u t * S.comm.dt) ^ 2 := by
        simpa [stackingProj] using convexOn_sub_sq_linear
          (stackingProj (fun X : StackingVars I N H ↦ X.comm.pEVd u t * S.comm.dt)
            (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring)) 0
      have hc : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
          (X.comm.pEVc u t * S.comm.dt) ^ 2 := by
        simpa [stackingProj] using convexOn_sub_sq_linear
          (stackingProj (fun X : StackingVars I N H ↦ X.comm.pEVc u t * S.comm.dt)
            (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring)) 0
      exact hd.add hc
    simpa [smul_eq_mul] using hsum.smul hS.comm_physical.alphaB_nonneg
  have hdisc : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
      discomfortCostAt S.comm X.comm t := by
    simp only [discomfortCostAt_apply]
    refine convexOn_finset_sum Finset.univ convex_univ fun i _ ↦ ?_
    have hsq : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
        (X.comm.tInB i t - S.comm.prefTemp i) ^ 2 :=
      convexOn_sub_sq_linear
        (stackingProj (fun X : StackingVars I N H ↦ X.comm.tInB i t)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) (S.comm.prefTemp i)
    exact hsq.smul (hS.comm_physical.betaAC_nonneg i)
  have hv2g : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ - v2gRevenueAt S X t := by
    have heq : (fun X : StackingVars I N H ↦ - v2gRevenueAt S X t) =
        fun X ↦ ∑ i : Fin I, (-S.v2gPrice t * S.comm.dt) * X.pV2G i t := by
      ext X; simp only [v2gRevenueAt_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [heq]
    refine convexOn_finset_sum Finset.univ convex_univ fun i _ ↦ ?_
    exact convexOn_linearMap (stackingProj
      (fun X : StackingVars I N H ↦ (-S.v2gPrice t * S.comm.dt) * X.pV2G i t)
      (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring))
  have heq : (fun X : StackingVars I N H ↦ batteryDegradationCostAt S.comm X.comm t +
      discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t) =
      fun X ↦ (batteryDegradationCostAt S.comm X.comm t + discomfortCostAt S.comm X.comm t) +
        (- v2gRevenueAt S X t) := by ext X; ring
  rw [heq]; exact (hbat.add hdisc).add hv2g

/-- Global convexity of `horizonCostTOU S` on `StackingVars I N H` under physical parameters. -/
theorem convexOn_horizonCostTOU {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    ConvexOn ℝ Set.univ (horizonCostTOU S) := by
  have hdef : horizonCostTOU S = fun X ↦ ∑ t : Fin H, slotCostTOU S X t :=
    funext (horizonCostTOU_apply S)
  rw [hdef]
  refine convexOn_finset_sum Finset.univ convex_univ fun t _ ↦ ?_
  have hgrid : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ gridCostAtTOU S.comm X.comm t := by
    simp only [gridCostAtTOU_apply]
    refine convexOn_finset_sum Finset.univ convex_univ fun i _ ↦ ?_
    exact convexOn_linearMap (stackingProj
      (fun X : StackingVars I N H ↦ S.comm.touPrice t * X.comm.pGrid i t * S.comm.dt)
      (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring))
  have heq : (fun X : StackingVars I N H ↦ slotCostTOU S X t) =
      fun X ↦ gridCostAtTOU S.comm X.comm t +
        (batteryDegradationCostAt S.comm X.comm t + discomfortCostAt S.comm X.comm t -
          v2gRevenueAt S X t) := by ext X; simp only [slotCostTOU_apply]; ring
  rw [heq]; exact hgrid.add (convexOn_slot_degrad_discomfort_v2g hS t)

/-- Global convexity of `horizonCostTPT S` on `StackingVars I N H` under physical parameters. -/
theorem convexOn_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) :
    ConvexOn ℝ Set.univ (horizonCostTPT S) := by
  have hdef : horizonCostTPT S = fun X ↦ totalGridCostTPT S.comm X.comm +
      ∑ t : Fin H, (batteryDegradationCostAt S.comm X.comm t +
        discomfortCostAt S.comm X.comm t - v2gRevenueAt S X t) :=
    funext (horizonCostTPT_apply S)
  rw [hdef]; simp only [totalGridCostTPT_apply]
  have henergy : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
      S.comm.tptEnergyPrice * (∑ t : Fin H, ∑ i : Fin I, X.comm.pGrid i t * S.comm.dt) := by
    have heq : (fun X : StackingVars I N H ↦
        S.comm.tptEnergyPrice * (∑ t : Fin H, ∑ i : Fin I, X.comm.pGrid i t * S.comm.dt)) =
        fun X ↦ ∑ t : Fin H, ∑ i : Fin I,
          (S.comm.tptEnergyPrice * S.comm.dt) * X.comm.pGrid i t := by
      ext X; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [heq]
    refine convexOn_finset_sum Finset.univ convex_univ fun t _ ↦
      convexOn_finset_sum Finset.univ convex_univ fun i _ ↦ ?_
    exact convexOn_linearMap (stackingProj
      (fun X : StackingVars I N H ↦ (S.comm.tptEnergyPrice * S.comm.dt) * X.comm.pGrid i t)
      (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring))
  have hpeak : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ S.comm.tptPeakPrice *
      (Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, X.comm.pGrid i t) := by
    have hsup : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
        Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, X.comm.pGrid i t := by
      refine convexOn_finset_sup' Finset.univ Finset.univ_nonempty fun t _ ↦
        convexOn_finset_sum Finset.univ convex_univ fun i _ ↦ ?_
      exact convexOn_linearMap (stackingProj (fun X : StackingVars I N H ↦ X.comm.pGrid i t)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    exact hsup.smul hS.comm_physical.tptPeakPrice_nonneg
  exact (henergy.add hpeak).add (convexOn_finset_sum Finset.univ convex_univ fun t _ ↦
    convexOn_slot_degrad_discomfort_v2g hS t)

/-- Convexity of the TOU objective on any fixed-binary feasible slice. -/
theorem convexOn_horizonCostTOU_slice {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S)
    (x₀ : Fin N → Fin H → ℝ) (y₀ : Fin I → Fin H → ℝ) :
    ConvexOn ℝ {X : StackingVars I N H | IsVSFeasible S X ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀}
      (horizonCostTOU S) :=
  (convexOn_horizonCostTOU hS).subset (Set.subset_univ _) (convex_vsFeasible_slice S x₀ y₀)

/-- Convexity of the TPT objective on any fixed-binary feasible slice. -/
theorem convexOn_horizonCostTPT_slice [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S)
    (x₀ : Fin N → Fin H → ℝ) (y₀ : Fin I → Fin H → ℝ) :
    ConvexOn ℝ {X : StackingVars I N H | IsVSFeasible S X ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀}
      (horizonCostTPT S) :=
  (convexOn_horizonCostTPT hS).subset (Set.subset_univ _) (convex_vsFeasible_slice S x₀ y₀)

end OptimizationS1

/-! ### Sharpness, errata separation, and joint non-vacuity witnesses -/

section Witnesses

private noncomputable def baseParams1 : StackingParams 1 1 1 :=
  { comm :=
      { dt := 1, evGroup := ![0], arrivalSlot := ![0], departureSlot := ![0],
        initSoc := ![2], desSoc := ![2], minSoc := ![0], maxSoc := ![10],
        maxCharge := ![5], maxDischarge := ![5], chargeEff := ![1], dischargeEff := ![1],
        alphaB := 1, bdLoad := ![![0]], outTemp := ![![20]], initTemp := ![20], prefTemp := ![20],
        capAC := ![1], resAC := ![1], modeAC := ![1], minAC := ![0], maxAC := ![4],
        betaAC := ![1], minTemp := ![15], maxTemp := ![25], maxRenew := ![![2]], maxGrid := ![10],
        touPrice := ![1], tptEnergyPrice := 1, tptPeakPrice := 1 }
    feeder :=
      { branchR := ![1 / 100], branchX := ![1 / 100], qLoad := ![![0]], vSubstation := ![1],
        minP := ![-10, -10], maxP := ![10, 10], minQ := ![-10, -10], maxQ := ![10, 10],
        minV := ![9 / 10, 9 / 10], maxV := ![11 / 10, 11 / 10] }
    maxV2B := ![2], maxV2G := ![5], maxETs := ![5], maxETb := ![5],
    v2gPrice := ![1], etPrice := ![1], bigM := 10 }

private def baseVars1 : StackingVars 1 1 1 :=
  { comm :=
      { pEVc := 0, pEVd := 0, bEV := fun _ _ ↦ 2, xBin := 0, pEVEx := 0, pAC := 0,
        tInB := fun _ _ ↦ 20, pRenew := 0, pGrid := 0, pRcEx := 0 }
    feeder := { pFlow := 0, qFlow := 0, voltage := fun _ _ ↦ 1 }
    pV2B := 0, pV2G := 0, pETs := 0, pETb := 0, yBin := 0 }

private lemma isPhysical_baseParams1_of {M : ℝ} (hM : 0 < M) (des : ℝ)
    (hdes : 0 ≤ des ∧ des ≤ 10) (bd : ℝ) (hbd : 0 ≤ bd) :
    IsPhysicalStackingParams
      { baseParams1 with
        comm := { baseParams1.comm with desSoc := ![des], bdLoad := ![![bd]] }
        bigM := M } := by
  simp only [isPhysicalStackingParams_iff, isPhysicalCommunityParams_iff,
    isPhysicalFeederParams_iff, baseParams1]
  refine ⟨⟨by norm_num, by norm_num, fun u ↦ ?_, fun i ↦ ?_, by norm_num, by norm_num,
      fun _ ↦ by norm_num⟩,
    ⟨fun _ ↦ by norm_num, fun k ↦ ?_, fun _ ↦ by norm_num⟩, fun _ ↦ by norm_num, hM⟩
  · fin_cases u; dsimp; exact ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hdes.1, hdes.2, by norm_num, by norm_num⟩
  · fin_cases i; dsimp; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun t ↦ ?_⟩
    fin_cases t; exact ⟨by norm_num, hbd⟩
  · fin_cases k <;> norm_num

private lemma isCommunityFeasible_one_disch (bd : ℝ) (hbd : 0 ≤ bd) :
    IsCommunityFeasible
      { baseParams1.comm with desSoc := ![0], bdLoad := ![![bd]] }
      { baseVars1.comm with
        pEVd := fun _ _ ↦ 2, bEV := 0, xBin := fun _ _ ↦ 1,
        pEVEx := fun _ _ ↦ 2, pRcEx := fun _ _ ↦ 2 - bd } := by
  simp only [isCommunityFeasible_iff, baseParams1, baseVars1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u t _; fin_cases u; fin_cases t; simp [evSocPrev_apply]
  · intro u; fin_cases u; rfl
  · intro u t; fin_cases u; fin_cases t; norm_num
  · intro u t; fin_cases u; fin_cases t; norm_num
  · intro u t; fin_cases u; fin_cases t; norm_num
  · intro u t; fin_cases u; fin_cases t; exact Optimization.isBinary_one
  · intro u t hnp; fin_cases u; fin_cases t; exact absurd (by simp [isParked_iff]) hnp
  · intro i t; fin_cases i; fin_cases t; simp [evSet_def]
  · intro i t; fin_cases i; fin_cases t
    simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply]
  · intro i t; fin_cases i; fin_cases t; norm_num
  · intro i t; fin_cases i; fin_cases t; norm_num
  · intro i t; fin_cases i; fin_cases t; norm_num
  · intro i t; fin_cases i; fin_cases t; norm_num
  · intro i t; fin_cases i; fin_cases t; simpa using hbd
  · intro i t; fin_cases i; fin_cases t; simp

private lemma isDistFlow_one_zero {rc : ℝ} (hrc_lo : -10 ≤ rc) (hrc_hi : rc ≤ 10) :
    IsDistFlowFeeder baseParams1.feeder
      { pFlow := ![fun _ ↦ 0, fun _ ↦ rc], qFlow := 0,
        voltage := ![fun _ ↦ 1, fun _ ↦ 1 - rc / 100] }
      (fun _ _ ↦ rc) ∧
    IsSubstationAnchored baseParams1.feeder
      { pFlow := ![fun _ ↦ 0, fun _ ↦ rc], qFlow := 0,
        voltage := ![fun _ ↦ 1, fun _ ↦ 1 - rc / 100] } := by
  refine ⟨?_, fun t ↦ by fin_cases t; simp [baseParams1]⟩
  simp only [isDistFlowFeeder_iff, baseParams1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t; fin_cases i; fin_cases t; norm_num
  · intro k t; fin_cases k
    · fin_cases t; norm_num
    · fin_cases t; change -10 ≤ rc ∧ rc ≤ 10; exact ⟨hrc_lo, hrc_hi⟩
  · intro i t; fin_cases i; fin_cases t; norm_num
  · intro k t; fin_cases k <;> (fin_cases t; norm_num)
  · intro i t; fin_cases i; fin_cases t
    change 1 - rc / 100 = 1 - (1 / 100 * rc + 1 / 100 * 0) / 1
    ring
  · intro k t; fin_cases k
    · fin_cases t; norm_num
    · fin_cases t; change 9 / 10 ≤ 1 - rc / 100 ∧ 1 - rc / 100 ≤ 11 / 10
      exact ⟨by linarith, by linarith⟩

/-- Sharpness witness for `exists_bigM_of_isConditional`: an insufficient Big-$M$ constant
(`bigM = 1`) rejects a physical point satisfying `IsCommunityFeasible`, `IsDistFlowFeeder`,
`IsSubstationAnchored`, `eq9/10/14/5_2/24`, and `IsConditionalV2XBalance` for any `yBin`. -/
theorem exists_conditional_not_bigM_of_smallM :
    ∃ (S : StackingParams 1 1 1) (X : StackingVars 1 1 1),
      IsPhysicalStackingParams S ∧
      IsCommunityFeasible S.comm X.comm ∧
      IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧
      (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
      (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧
      (∀ t, etMarketBalance X t) ∧
      IsConditionalV2XBalance X ∧
      ∀ yBin : Fin 1 → Fin 1 → ℝ, ¬ IsBigMV2XBalance S { X with yBin := yBin } := by
  let S : StackingParams 1 1 1 :=
    { baseParams1 with
      comm := { baseParams1.comm with desSoc := ![0], bdLoad := ![![0]] }, bigM := 1 }
  let X : StackingVars 1 1 1 :=
    { baseVars1 with
      comm := { baseVars1.comm with
        pEVd := fun _ _ ↦ 2, bEV := 0, xBin := fun _ _ ↦ 1,
        pEVEx := fun _ _ ↦ 2, pRcEx := fun _ _ ↦ 2 }
      feeder :=
        { pFlow := ![fun _ ↦ 0, fun _ ↦ 2], qFlow := 0,
          voltage := ![fun _ ↦ 1, fun _ ↦ 1 - 2 / 100] }
      pV2G := fun _ _ ↦ 2 }
  obtain ⟨hF, hSub⟩ := isDistFlow_one_zero (rc := 2) (by norm_num) (by norm_num)
  have hcomm : IsCommunityFeasible S.comm X.comm := by
    simpa [S, X] using isCommunityFeasible_one_disch 0 le_rfl
  refine ⟨S, X, isPhysical_baseParams1_of one_pos 0 (by norm_num) 0 le_rfl, hcomm, hF, hSub,
    fun i t ↦ by fin_cases i; fin_cases t; simp [S, X, baseParams1, baseVars1],
    fun i t ↦ by fin_cases i; fin_cases t; simp [S, X, baseParams1]; norm_num,
    fun i t ↦ by fin_cases i; fin_cases t; simp [S, X, baseParams1, baseVars1],
    fun i t ↦ by fin_cases i; fin_cases t; simp [S, X, baseParams1, baseVars1],
    fun t ↦ by fin_cases t; simp [etMarketBalance_iff, X, baseVars1],
    fun i t ↦ by fin_cases i; fin_cases t; simp [X, baseVars1],
    fun yBin hbig ↦ ?_⟩
  rcases isBigMV2XBalance_iff S { X with yBin := yBin } |>.mp hbig 0 0 with
    ⟨hy, _, _, _, _, _, h3u, _, _⟩
  dsimp [S, X, baseVars1] at hy h3u
  have hle : (1 - yBin 0 0 : ℝ) ≤ 1 := sub_le_self 1 hy.nonneg
  linarith

/-- Boundary ambiguity witness for line 428: at `p_{\mathrm{Rc,Ex}}^{0,0} = 0`, both `yBin = 0` and
`yBin = 1` satisfy `IsVSFeasible S`, refuting the claim that `y^{i,t} = 0` implies
`0 < p_{\mathrm{Rc,Ex}}^{i,t}`. -/
theorem bigM_boundary_dual_yBin_witness :
    ∃ (S : StackingParams 1 1 1) (X₀ X₁ : StackingVars 1 1 1),
      IsPhysicalStackingParams S ∧ IsVSFeasible S X₀ ∧ IsVSFeasible S X₁ ∧
      X₀.comm.pRcEx 0 0 = 0 ∧ X₁.comm.pRcEx 0 0 = 0 ∧
      X₀.yBin 0 0 = 0 ∧ X₁.yBin 0 0 = 1 ∧ ¬ (0 < X₀.comm.pRcEx 0 0) := by
  let S : StackingParams 1 1 1 := baseParams1
  let X₀ : StackingVars 1 1 1 := baseVars1
  let X₁ : StackingVars 1 1 1 := { baseVars1 with yBin := fun _ _ ↦ 1 }
  have hS : IsPhysicalStackingParams S :=
    isPhysical_baseParams1_of (M := 10) (by norm_num) 2 (by norm_num) 0 le_rfl
  have hcomm : IsCommunityFeasible S.comm baseVars1.comm := by
    simp only [isCommunityFeasible_iff, S, baseParams1, baseVars1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u t _; fin_cases u; fin_cases t; simp [evSocPrev_apply]
    · intro u; fin_cases u; rfl
    · intro u t; fin_cases u; fin_cases t; norm_num
    · intro u t; fin_cases u; fin_cases t; norm_num
    · intro u t; fin_cases u; fin_cases t; norm_num
    · intro u t; fin_cases u; fin_cases t; exact Optimization.isBinary_zero
    · intro u t hnp; fin_cases u; fin_cases t; exact absurd (by simp [isParked_iff]) hnp
    · intro i t; fin_cases i; fin_cases t; simp [evSet_def]
    · intro i t; fin_cases i; fin_cases t
      simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply]
    · intro i t; fin_cases i; fin_cases t; norm_num
    · intro i t; fin_cases i; fin_cases t; norm_num
    · intro i t; fin_cases i; fin_cases t; norm_num
    · intro i t; fin_cases i; fin_cases t; norm_num
    · intro i t; fin_cases i; fin_cases t; norm_num
    · intro i t; fin_cases i; fin_cases t; norm_num
  have hfeed : IsDistFlowFeeder S.feeder baseVars1.feeder baseVars1.comm.pRcEx := by
    simp only [isDistFlowFeeder_iff, S, baseParams1, baseVars1]
    refine ⟨fun i t ↦ by fin_cases i; fin_cases t; simp,
      fun k t ↦ by fin_cases k <;> fin_cases t <;> norm_num,
      fun i t ↦ by fin_cases i; fin_cases t; simp,
      fun k t ↦ by fin_cases k <;> fin_cases t <;> norm_num,
      fun i t ↦ by fin_cases i; fin_cases t; simp,
      fun k t ↦ by fin_cases k <;> fin_cases t <;> norm_num⟩
  have hsub : IsSubstationAnchored S.feeder baseVars1.feeder :=
    fun t ↦ by fin_cases t; simp [S, baseParams1, baseVars1]
  refine ⟨S, X₀, X₁, hS, ?_, ?_, rfl, rfl, rfl, rfl, by simp [X₀, baseVars1]⟩
  · rw [isVSFeasible_iff]
    refine ⟨hcomm, hfeed, hsub,
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₀, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₀, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₀, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₀, baseParams1, baseVars1],
      fun t ↦ by fin_cases t; simp [etMarketBalance_iff, X₀, baseVars1], ?_⟩
    rw [isBigMV2XBalance_iff]
    intro i t; fin_cases i; fin_cases t; simp [S, X₀, baseParams1, baseVars1]
  · rw [isVSFeasible_iff]
    refine ⟨hcomm, hfeed, hsub,
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1],
      fun t ↦ by fin_cases t; simp [etMarketBalance_iff, X₁, baseVars1], ?_⟩
    rw [isBigMV2XBalance_iff]
    intro i t; fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1]

/-- Decoupling witness for `p_{\mathrm{V2B}}` in `S1`: modifying `p_{\mathrm{V2B}}` within
`[0, \overline{P}_{\mathrm{V2B}}]` preserves `IsVSFeasible S` and leaves both `horizonCostTOU`
and `horizonCostTPT` unchanged, even while violating `IsV2BPriorityCoupled S`. -/
theorem v2b_decoupled_in_S1_witness :
    ∃ (S : StackingParams 1 1 1) (X₁ X₂ : StackingVars 1 1 1),
      IsPhysicalStackingParams S ∧
      IsVSCoupledFeasible S X₁ ∧
      IsVSFeasible S X₂ ∧
      ¬ IsV2BPriorityCoupled S X₂ ∧
      X₁.pV2B 0 0 ≠ X₂.pV2B 0 0 ∧
      horizonCostTOU S X₁ = horizonCostTOU S X₂ ∧
      horizonCostTPT S X₁ = horizonCostTPT S X₂ := by
  let S : StackingParams 1 1 1 :=
    { baseParams1 with
      comm := { baseParams1.comm with desSoc := ![0], bdLoad := ![![1]] } }
  let X₁ : StackingVars 1 1 1 :=
    { baseVars1 with
      comm := { baseVars1.comm with
        pEVd := fun _ _ ↦ 2, bEV := 0, xBin := fun _ _ ↦ 1,
        pEVEx := fun _ _ ↦ 2, pRcEx := fun _ _ ↦ 1 }
      feeder :=
        { pFlow := ![fun _ ↦ 0, fun _ ↦ 1], qFlow := 0,
          voltage := ![fun _ ↦ 1, fun _ ↦ 1 - 1 / 100] }
      pV2B := fun _ _ ↦ 1, pV2G := fun _ _ ↦ 1, yBin := 0 }
  let X₂ : StackingVars 1 1 1 := { X₁ with pV2B := 0 }
  obtain ⟨hF, hSub⟩ := isDistFlow_one_zero (rc := 1) (by norm_num) (by norm_num)
  have hcomm : IsCommunityFeasible S.comm X₁.comm := by
    simpa [S, X₁, show (2 : ℝ) - 1 = 1 by norm_num] using
      isCommunityFeasible_one_disch 1 zero_le_one
  have hvs₁ : IsVSFeasible S X₁ := by
    rw [isVSFeasible_iff]
    refine ⟨hcomm, hF, hSub,
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1],
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1],
      fun t ↦ by fin_cases t; simp [etMarketBalance_iff, X₁, baseVars1], ?_⟩
    rw [isBigMV2XBalance_iff]
    intro i t; fin_cases i; fin_cases t; simp [S, X₁, baseParams1, baseVars1]
  have hcoup₁ : IsV2BPriorityCoupled S X₁ := by
    rw [isV2BPriorityCoupled_iff]
    intro i t; fin_cases i; fin_cases t
    simp [v2bPriorityTarget_apply, S, X₁, baseParams1, baseVars1]
  have hvs₂ : IsVSFeasible S X₂ := by
    rw [isVSFeasible_iff]
    refine ⟨hvs₁.community, hvs₁.feeder, hvs₁.substationAnchored,
      fun i t ↦ by fin_cases i; fin_cases t; simp [S, X₂, baseParams1],
      hvs₁.v2g_bounds, hvs₁.ets_bounds, hvs₁.etb_bounds, hvs₁.et_balance, hvs₁.bigM_balance⟩
  refine ⟨S, X₁, X₂,
    isPhysical_baseParams1_of (M := 10) (by norm_num) 0 (by norm_num) 1 zero_le_one,
    ⟨hvs₁, hcoup₁⟩, hvs₂, fun hc ↦ ?_, by simp [X₁, X₂], ?_, ?_⟩
  · have h0 := (isV2BPriorityCoupled_iff S X₂).mp hc 0 0
    simp [v2bPriorityTarget_apply, S, X₂, X₁, baseParams1, baseVars1] at h0
  · simp [horizonCostTOU_apply, slotCostTOU_apply, v2gRevenueAt_apply, X₂]
  · simp [horizonCostTPT_apply, v2gRevenueAt_apply, X₂]

/-- Non-degenerate joint witness (`I = 2`, `N = 3`, `H = 4`) satisfying physical admissibility,
coupled value-stacking feasibility `IsVSCoupledFeasible`, positive V2G export, positive balanced
local energy trading (`0 < ∑ pETs = ∑ pETb`), positive V2B allocation, and positive feeder
branch resistances. -/
theorem exists_vsFeasible_witness :
    ∃ (S : StackingParams 2 3 4) (X : StackingVars 2 3 4),
      IsPhysicalStackingParams S ∧ IsVSCoupledFeasible S X ∧
      (∃ i t, 0 < X.pV2G i t) ∧
      (∃ t, 0 < ∑ i : Fin 2, X.pETs i t ∧ ∑ i : Fin 2, X.pETs i t = ∑ i : Fin 2, X.pETb i t) ∧
      (∃ i t, 0 < X.pETs i t) ∧ (∃ i t, 0 < X.pETb i t) ∧
      (∃ i t, 0 < X.pV2B i t) ∧ (∀ i, 0 < S.feeder.branchR i) := by
  let S : StackingParams 2 3 4 :=
    { comm :=
        { dt := 1, evGroup := ![0, 0, 1], arrivalSlot := ![0, 1, 0], departureSlot := ![3, 3, 3],
          initSoc := ![4, 5, 2], desSoc := ![4, 4, 3], minSoc := ![1, 1, 1],
          maxSoc := ![10, 10, 10], maxCharge := ![6, 6, 6], maxDischarge := ![6, 6, 6],
          chargeEff := ![1, 1, 1], dischargeEff := ![1, 1, 1], alphaB := 1,
          bdLoad := ![![3, 3, 2, 3], ![2, 2, 3, 2]],
          outTemp := ![![26, 26, 26, 26], ![20, 20, 20, 20]], initTemp := ![24, 22],
          prefTemp := ![24, 22], capAC := ![2, 2], resAC := ![1, 1], modeAC := ![1, -1],
          minAC := ![0, 0], maxAC := ![4, 4], betaAC := ![1, 2],
          minTemp := ![20, 18], maxTemp := ![28, 26],
          maxRenew := ![![2, 2, 2, 2], ![2, 2, 2, 2]], maxGrid := ![10, 10],
          touPrice := ![1, 2, 3, 1], tptEnergyPrice := 1, tptPeakPrice := 2 }
      feeder :=
        { branchR := ![1 / 1000, 1 / 1000], branchX := ![1 / 1000, 1 / 1000],
          qLoad := fun _ _ ↦ 0, vSubstation := fun _ ↦ 1,
          minP := fun _ ↦ -20, maxP := fun _ ↦ 20, minQ := fun _ ↦ -10, maxQ := fun _ ↦ 10,
          minV := fun _ ↦ 95 / 100, maxV := fun _ ↦ 105 / 100 }
      maxV2B := ![5, 5], maxV2G := ![5, 5], maxETs := ![5, 5], maxETb := ![5, 5],
      v2gPrice := ![1, 1, 2, 1], etPrice := ![1, 2, 2, 1], bigM := 20 }
  let X : StackingVars 2 3 4 :=
    { comm :=
        { pEVc := ![![4, 0, 0, 2], ![0, 0, 0, 2], ![1, 1, 0, 0]]
          pEVd := ![![0, 2, 4, 0], ![0, 0, 3, 0], ![0, 0, 0, 1]]
          bEV := ![![8, 6, 2, 4], ![5, 5, 2, 4], ![3, 4, 4, 3]]
          xBin := ![![0, 1, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
          pEVEx := ![![-4, 2, 7, -4], ![-1, -1, 0, 1]]
          pAC := ![![2, 2, 2, 2], ![2, 2, 2, 2]]
          tInB := ![![24, 24, 24, 24], ![22, 22, 22, 22]]
          pRenew := ![![1, 2, 1, 1], ![1, 1, 1, 1]]
          pGrid := ![![8, 1, 0, 8], ![4, 4, 2, 2]]
          pRcEx := ![![-8, -1, 4, -8], ![-4, -4, -4, -2]] }
      feeder :=
        { pFlow := ![![10, 10, 10, 10], ![2, 9, 14, 2], ![-2, 5, 10, 0]]
          qFlow := 0
          voltage := ![![1, 1, 1, 1],
            ![998 / 1000, 991 / 1000, 986 / 1000, 998 / 1000],
            ![1, 986 / 1000, 976 / 1000, 998 / 1000]] }
      pV2B := ![![0, 2, 3, 0], ![0, 0, 0, 1]]
      pV2G := ![![0, 0, 2, 0], ![0, 0, 0, 0]]
      pETs := ![![0, 0, 2, 0], ![0, 0, 0, 0]]
      pETb := ![![0, 0, 0, 0], ![0, 0, 2, 0]]
      yBin := ![![1, 1, 0, 1], ![1, 1, 1, 1]] }
  refine ⟨S, X, ?_, ⟨?_, ?_⟩,
    ⟨0, 2, by simp [X]⟩, ⟨2, by simp [Fin.sum_univ_two, X], by simp [Fin.sum_univ_two, X]⟩,
    ⟨0, 2, by simp [X]⟩, ⟨1, 2, by simp [X]⟩, ⟨0, 1, by simp [X]⟩,
    fun i ↦ by fin_cases i <;> simp [S]⟩
  · simp only [isPhysicalStackingParams_iff, isPhysicalCommunityParams_iff,
      isPhysicalFeederParams_iff, S]
    refine ⟨⟨by norm_num, by norm_num, fun u ↦ ?_, fun i ↦ ?_, by norm_num, by norm_num,
        fun t ↦ ?_⟩,
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun k ↦ by fin_cases k <;> norm_num,
        fun t ↦ by fin_cases t <;> norm_num⟩,
      fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
    · fin_cases u <;> norm_num
    · fin_cases i <;>
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, fun t ↦ by fin_cases t <;> norm_num⟩
    · fin_cases t <;> norm_num
  · rw [isVSFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isCommunityFeasible_iff, S, X]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u t hpark; fin_cases u <;> fin_cases t <;>
          simp [evSocPrev_apply, isParked_iff] at hpark ⊢ <;> norm_num
      · intro u; fin_cases u <;> norm_num
      · intro u t; fin_cases u <;> fin_cases t <;> norm_num
      · intro u t; fin_cases u <;> fin_cases t <;> norm_num
      · intro u t; fin_cases u <;> fin_cases t <;> norm_num
      · intro u t; fin_cases u <;> fin_cases t <;>
          first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one
      · intro u t hnp; fin_cases u <;> fin_cases t <;>
          simp [isParked_iff] at hnp; norm_num
      · intro i t
        have hset0 : evSet S.comm 0 = {0, 1} := by
          ext u; fin_cases u <;> simp [mem_evSet_iff, S]
        have hset1 : evSet S.comm 1 = {2} := by
          ext u; fin_cases u <;> simp [mem_evSet_iff, S]
        fin_cases i
        · rw [show evSet S.comm ((fun i : Fin 2 ↦ i) ⟨0, by omega⟩) = {0, 1} from hset0]
          fin_cases t <;> (dsimp; norm_num)
        · rw [show evSet S.comm ((fun i : Fin 2 ↦ i) ⟨1, by omega⟩) = {2} from hset1]
          fin_cases t <;> simp
      · intro i t; fin_cases i <;> fin_cases t <;>
          simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply] <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · simp only [isDistFlowFeeder_iff, S, X]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro k t; fin_cases k <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro k t; fin_cases k <;> fin_cases t <;> norm_num
      · intro i t; fin_cases i <;> fin_cases t <;> norm_num
      · intro k t; fin_cases k <;> fin_cases t <;> norm_num
    · intro t; fin_cases t <;> simp [S, X]
    · intro i t; fin_cases i <;> fin_cases t <;> dsimp [S, X] <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> dsimp [S, X] <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> dsimp [S, X] <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> dsimp [S, X] <;> norm_num
    · intro t; fin_cases t <;> simp [etMarketBalance_iff, Fin.sum_univ_two, X]
    · rw [isBigMV2XBalance_iff]
      intro i t; fin_cases i <;> fin_cases t <;>
        simp [Optimization.isBinary_iff, S, X] <;> norm_num
  · rw [isV2BPriorityCoupled_iff]
    intro i t; fin_cases i <;> fin_cases t <;> simp [v2bPriorityTarget_apply, S, X] <;> norm_num

end Witnesses

end Papers.arxiv_2502_09290
