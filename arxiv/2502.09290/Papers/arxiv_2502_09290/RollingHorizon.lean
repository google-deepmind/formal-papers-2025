module
/- Source paper attribution (adapted work):
   Adapted from Canchen Jiang, Ariel Liebman, Bo Jie, Hao Wang
   (https://arxiv.org/abs/2502.09290); copyright (c) 2025 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/
public import Papers.arxiv_2502_09290.ValueStacking
/-!
# Dynamic Shrinking-Window Rolling-Horizon Optimization (`Algorithm 1`)
Formalization of Section 4.3 (`fig: dynamic window`, `S1` over $\mathcal{H}_{t_0}$, and
`Algorithm 1`,
lines 473–518) of Canchen Jiang, Ariel Liebman, Bo Jie, and Hao Wang (`arXiv:2502.09290v2`).
## Main declarations (all in `namespace Papers.arxiv_2502_09290`)
- **Shrinking windows & causal agreement**: `shrinkingWindow`, `shrinkingWindow_zero`,
  `shrinkingWindow_last`, `shrinkingWindow_antitone`, `card_shrinkingWindow`,
  `shrinkingWindow_nonempty`, `AgreesAt`, `AgreesBefore`, `AgreesStaticParams`, `AgreesParamsUpTo`.
- **Shrinking-window MIQP (`S1` at `t₀`)**: `prefixFixedSet`, `coupledPrefixFixedSet`,
  `shrinkingCostTOU`, `horizonCostTOU_eq_prefix_add_shrinkingCostTOU`,
  `isMinOn_horizonCostTOU_iff_shrinkingCostTOU`, `isClosed_prefixFixedSet`,
  `isCompact_prefixFixedSet`, `isCompact_coupledPrefixFixedSet`, `exists_isMinOn_rhoStep_TOU`,
  `exists_isMinOn_rhoStep_TPT`, `exists_isMinOn_coupled_rhoStep_TOU`,
  `exists_isMinOn_coupled_rhoStep_TPT`, `convex_prefixFixedSet_slice`, `convexOn_shrinkingCostTOU`,
  `convexOn_shrinkingCostTOU_slice`.
- **Execution (`Algorithm 1`), offline bounds & witness**: `IsRHOExecutionTOU`,
  `IsRHOExecutionTPT`, `IsRHOExecutionCoupledTOU`, `IsRHOExecutionCoupledTPT`,
  `isVSFeasible_of_isRHOExecutionTOU`, `isVSFeasible_of_isRHOExecutionTPT`,
  `isVSCoupledFeasible_of_isRHOExecutionCoupledTOU`,
  `isVSCoupledFeasible_of_isRHOExecutionCoupledTPT`, `offline_le_rho_cost_TOU`,
  `offline_le_rho_cost_TPT`, `offline_le_coupled_rho_cost_TOU`, `offline_le_coupled_rho_cost_TPT`,
  `isRHOExecutionTOU_of_perfectPrediction`, `isRHOExecutionTPT_of_perfectPrediction`,
  `isRHOExecutionCoupledTOU_of_perfectPrediction`, `isRHOExecutionCoupledTPT_of_perfectPrediction`,
  `isMinOn_of_isRHOExecutionTOU_perfectPrediction`,
  `isMinOn_of_isRHOExecutionTPT_perfectPrediction`,
  `exists_rho_perfect_and_forecast_error_witness`.
## Source correspondence
Section 4.3 (lines 473–518) of `main.tex`: `shrinkingWindow` (`fig: dynamic window`, l. 480);
`AgreesAt`, `AgreesBefore`, `AgreesParamsUpTo`, `prefixFixedSet` (`Algorithm 1`, ll. 510–515);
`shrinkingCostTOU`, `exists_isMinOn_rhoStep_TOU`, `exists_isMinOn_rhoStep_TPT`,
`convex_prefixFixedSet_slice` (MIQP `S1`, ll. 485–496); `IsRHOExecutionTOU`, `IsRHOExecutionTPT`,
`offline_le_rho_cost_TOU`, `offline_le_rho_cost_TPT`, `isRHOExecutionTOU_of_perfectPrediction`,
`isRHOExecutionTPT_of_perfectPrediction`, `exists_rho_perfect_and_forecast_error_witness` (ll.
495–518).
-/
@[expose] public section
namespace Papers.arxiv_2502_09290

/-! ### Shrinking time windows and causal agreement -/

section ShrinkingWindows

/-- Dynamic shrinking time window `\mathcal{H}_{t_0} = \{t \in \mathrm{Fin}\,H \mid t_0 \le t\}`
from `fig: dynamic window` and `Algorithm 1`. -/
def shrinkingWindow (H : ℕ) (t₀ : Fin H) : Finset (Fin H) := Finset.univ.filter (t₀ ≤ ·)

lemma shrinkingWindow_def (H : ℕ) (t₀ : Fin H) :
    shrinkingWindow H t₀ = Finset.univ.filter (t₀ ≤ ·) := rfl
@[simp, grind =]
lemma mem_shrinkingWindow_iff {H : ℕ} {t₀ t : Fin H} : t ∈ shrinkingWindow H t₀ ↔ t₀ ≤ t := by
  simp [shrinkingWindow_def]

/-- At the initial slot `0`, the shrinking window covers the entire horizon `Finset.univ`. -/
@[simp] theorem shrinkingWindow_zero (H : ℕ) [NeZero H] : shrinkingWindow H 0 = Finset.univ := by
  ext t; simp

/-- At the terminal slot `Fin.last n`, the shrinking window reduces to `{Fin.last n}`. -/
@[simp] theorem shrinkingWindow_last (n : ℕ) :
    shrinkingWindow (n + 1) (Fin.last n) = {Fin.last n} := by
  ext t; simp only [mem_shrinkingWindow_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm (Fin.le_last t) h, fun h ↦ h ▸ le_rfl⟩

/-- The shrinking window map `t₀ ↦ shrinkingWindow H t₀` is antitone. -/
theorem shrinkingWindow_antitone (H : ℕ) : Antitone (shrinkingWindow H) := fun _ _ hab _ ht ↦
  mem_shrinkingWindow_iff.mpr (hab.trans (mem_shrinkingWindow_iff.mp ht))

/-- Cardinality of the shrinking window `\mathcal{H}_{t_0}` equals `H - t₀.val`. -/
@[simp] theorem card_shrinkingWindow (H : ℕ) (t₀ : Fin H) :
    (shrinkingWindow H t₀).card = H - t₀.val := by
  let f : Fin (H - t₀.val) → Fin H := fun k ↦ ⟨t₀.val + k.val, by omega⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have hval := congrArg Fin.val hab; dsimp [f] at hval; omega)
  have himg : shrinkingWindow H t₀ = Finset.univ.image f := by
    ext t; simp only [mem_shrinkingWindow_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ht ↦ ⟨⟨t.val - t₀.val, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩, ?_⟩
    rintro ⟨k, rfl⟩; exact Fin.le_def.mpr (by dsimp [f]; omega)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every shrinking window `\mathcal{H}_{t_0}` is nonempty. -/
theorem shrinkingWindow_nonempty (H : ℕ) (t₀ : Fin H) : (shrinkingWindow H t₀).Nonempty :=
  ⟨t₀, mem_shrinkingWindow_iff.mpr le_rfl⟩

end ShrinkingWindows

section CausalAgreement

variable {I N H : ℕ}

/-- Single-slot agreement between decision vectors `X` and `Y` at time slot `t₀`
(`\mathbf{P}_{\mathrm{decision}}^{t_0}`), covering all community, EVPL, HVAC, distribution feeder,
V2X, and binary indicator variables. -/
def AgreesAt (t₀ : Fin H) (X Y : StackingVars I N H) : Prop :=
  (∀ u : Fin N, X.comm.pEVc u t₀ = Y.comm.pEVc u t₀ ∧ X.comm.pEVd u t₀ = Y.comm.pEVd u t₀ ∧
    X.comm.bEV u t₀ = Y.comm.bEV u t₀ ∧ X.comm.xBin u t₀ = Y.comm.xBin u t₀) ∧
  (∀ i : Fin I, X.comm.pEVEx i t₀ = Y.comm.pEVEx i t₀ ∧ X.comm.pAC i t₀ = Y.comm.pAC i t₀ ∧
    X.comm.tInB i t₀ = Y.comm.tInB i t₀ ∧ X.comm.pRenew i t₀ = Y.comm.pRenew i t₀ ∧
    X.comm.pGrid i t₀ = Y.comm.pGrid i t₀ ∧ X.comm.pRcEx i t₀ = Y.comm.pRcEx i t₀) ∧
  (∀ k : Fin (I + 1), X.feeder.pFlow k t₀ = Y.feeder.pFlow k t₀ ∧
    X.feeder.qFlow k t₀ = Y.feeder.qFlow k t₀ ∧ X.feeder.voltage k t₀ = Y.feeder.voltage k t₀) ∧
  (∀ i : Fin I, X.pV2B i t₀ = Y.pV2B i t₀ ∧ X.pV2G i t₀ = Y.pV2G i t₀ ∧
    X.pETs i t₀ = Y.pETs i t₀ ∧ X.pETb i t₀ = Y.pETb i t₀ ∧ X.yBin i t₀ = Y.yBin i t₀)

lemma agreesAt_def (t₀ : Fin H) (X Y : StackingVars I N H) :
    AgreesAt t₀ X Y = ((∀ u, X.comm.pEVc u t₀ = Y.comm.pEVc u t₀ ∧
      X.comm.pEVd u t₀ = Y.comm.pEVd u t₀ ∧ X.comm.bEV u t₀ = Y.comm.bEV u t₀ ∧
      X.comm.xBin u t₀ = Y.comm.xBin u t₀) ∧ (∀ i, X.comm.pEVEx i t₀ = Y.comm.pEVEx i t₀ ∧
      X.comm.pAC i t₀ = Y.comm.pAC i t₀ ∧ X.comm.tInB i t₀ = Y.comm.tInB i t₀ ∧
      X.comm.pRenew i t₀ = Y.comm.pRenew i t₀ ∧ X.comm.pGrid i t₀ = Y.comm.pGrid i t₀ ∧
      X.comm.pRcEx i t₀ = Y.comm.pRcEx i t₀) ∧ (∀ k, X.feeder.pFlow k t₀ = Y.feeder.pFlow k t₀ ∧
      X.feeder.qFlow k t₀ = Y.feeder.qFlow k t₀ ∧ X.feeder.voltage k t₀ = Y.feeder.voltage k t₀) ∧
      (∀ i, X.pV2B i t₀ = Y.pV2B i t₀ ∧ X.pV2G i t₀ = Y.pV2G i t₀ ∧
      X.pETs i t₀ = Y.pETs i t₀ ∧ X.pETb i t₀ = Y.pETb i t₀ ∧ X.yBin i t₀ = Y.yBin i t₀)) := rfl

@[simp, grind =]
lemma agreesAt_iff (t₀ : Fin H) (X Y : StackingVars I N H) :
    AgreesAt t₀ X Y ↔ (∀ u, X.comm.pEVc u t₀ = Y.comm.pEVc u t₀ ∧
      X.comm.pEVd u t₀ = Y.comm.pEVd u t₀ ∧ X.comm.bEV u t₀ = Y.comm.bEV u t₀ ∧
      X.comm.xBin u t₀ = Y.comm.xBin u t₀) ∧ (∀ i, X.comm.pEVEx i t₀ = Y.comm.pEVEx i t₀ ∧
      X.comm.pAC i t₀ = Y.comm.pAC i t₀ ∧ X.comm.tInB i t₀ = Y.comm.tInB i t₀ ∧
      X.comm.pRenew i t₀ = Y.comm.pRenew i t₀ ∧ X.comm.pGrid i t₀ = Y.comm.pGrid i t₀ ∧
      X.comm.pRcEx i t₀ = Y.comm.pRcEx i t₀) ∧ (∀ k, X.feeder.pFlow k t₀ = Y.feeder.pFlow k t₀ ∧
      X.feeder.qFlow k t₀ = Y.feeder.qFlow k t₀ ∧ X.feeder.voltage k t₀ = Y.feeder.voltage k t₀) ∧
      (∀ i, X.pV2B i t₀ = Y.pV2B i t₀ ∧ X.pV2G i t₀ = Y.pV2G i t₀ ∧
      X.pETs i t₀ = Y.pETs i t₀ ∧ X.pETb i t₀ = Y.pETb i t₀ ∧
      X.yBin i t₀ = Y.yBin i t₀) := Iff.rfl

lemma agreesAt_refl (t₀ : Fin H) (X : StackingVars I N H) : AgreesAt t₀ X X := by
  simp [agreesAt_iff]
lemma agreesAt_symm {t₀ : Fin H} {X Y : StackingVars I N H} (h : AgreesAt t₀ X Y) :
    AgreesAt t₀ Y X := by
  rw [agreesAt_iff] at h ⊢
  refine ⟨fun u ↦ let ⟨a, b, c, d⟩ := h.1 u; ⟨a.symm, b.symm, c.symm, d.symm⟩,
    fun i ↦ let ⟨a, b, c, d, e, f⟩ := h.2.1 i; ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm⟩,
    fun k ↦ let ⟨a, b, c⟩ := h.2.2.1 k; ⟨a.symm, b.symm, c.symm⟩,
    fun i ↦ let ⟨a, b, c, d, e⟩ := h.2.2.2 i; ⟨a.symm, b.symm, c.symm, d.symm, e.symm⟩⟩
lemma agreesAt_trans {t₀ : Fin H} {X Y Z : StackingVars I N H}
    (hXY : AgreesAt t₀ X Y) (hYZ : AgreesAt t₀ Y Z) : AgreesAt t₀ X Z := by
  rw [agreesAt_iff] at hXY hYZ ⊢
  refine ⟨fun u ↦ let ⟨a1, a2, a3, a4⟩ := hXY.1 u; let ⟨b1, b2, b3, b4⟩ := hYZ.1 u
      ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩,
    fun i ↦ let ⟨a1, a2, a3, a4, a5, a6⟩ := hXY.2.1 i; let ⟨b1, b2, b3, b4, b5, b6⟩ := hYZ.2.1 i
      ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩,
    fun k ↦ let ⟨a1, a2, a3⟩ := hXY.2.2.1 k; let ⟨b1, b2, b3⟩ := hYZ.2.2.1 k
      ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩,
    fun i ↦ let ⟨a1, a2, a3, a4, a5⟩ := hXY.2.2.2 i; let ⟨b1, b2, b3, b4, b5⟩ := hYZ.2.2.2 i
      ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩⟩

section AgreesAtProjections
variable {t₀ : Fin H} {X Y : StackingVars I N H}

lemma AgreesAt.pEVc (h : AgreesAt t₀ X Y) (u) : X.comm.pEVc u t₀ = Y.comm.pEVc u t₀ := (h.1 u).1
lemma AgreesAt.pEVd (h : AgreesAt t₀ X Y) (u) : X.comm.pEVd u t₀ = Y.comm.pEVd u t₀ := (h.1 u).2.1
lemma AgreesAt.bEV (h : AgreesAt t₀ X Y) (u) : X.comm.bEV u t₀ = Y.comm.bEV u t₀ := (h.1 u).2.2.1
lemma AgreesAt.xBin (h : AgreesAt t₀ X Y) (u) : X.comm.xBin u t₀ = Y.comm.xBin u t₀ := (h.1 u).2.2.2
lemma AgreesAt.pEVEx (h : AgreesAt t₀ X Y) (i : Fin I) :
    X.comm.pEVEx i t₀ = Y.comm.pEVEx i t₀ := (h.2.1 i).1
lemma AgreesAt.pAC (h : AgreesAt t₀ X Y) (i) : X.comm.pAC i t₀ = Y.comm.pAC i t₀ := (h.2.1 i).2.1
lemma AgreesAt.tInB (h : AgreesAt t₀ X Y) (i : Fin I) :
    X.comm.tInB i t₀ = Y.comm.tInB i t₀ := (h.2.1 i).2.2.1
lemma AgreesAt.pRenew (h : AgreesAt t₀ X Y) (i : Fin I) :
    X.comm.pRenew i t₀ = Y.comm.pRenew i t₀ := (h.2.1 i).2.2.2.1
lemma AgreesAt.pGrid (h : AgreesAt t₀ X Y) (i : Fin I) :
    X.comm.pGrid i t₀ = Y.comm.pGrid i t₀ := (h.2.1 i).2.2.2.2.1
lemma AgreesAt.pRcEx (h : AgreesAt t₀ X Y) (i : Fin I) :
    X.comm.pRcEx i t₀ = Y.comm.pRcEx i t₀ := (h.2.1 i).2.2.2.2.2
lemma AgreesAt.pFlow (h : AgreesAt t₀ X Y) (k : Fin (I + 1)) :
    X.feeder.pFlow k t₀ = Y.feeder.pFlow k t₀ := (h.2.2.1 k).1
lemma AgreesAt.qFlow (h : AgreesAt t₀ X Y) (k : Fin (I + 1)) :
    X.feeder.qFlow k t₀ = Y.feeder.qFlow k t₀ := (h.2.2.1 k).2.1
lemma AgreesAt.voltage (h : AgreesAt t₀ X Y) (k : Fin (I + 1)) :
    X.feeder.voltage k t₀ = Y.feeder.voltage k t₀ := (h.2.2.1 k).2.2
lemma AgreesAt.pV2B (h : AgreesAt t₀ X Y) (i) : X.pV2B i t₀ = Y.pV2B i t₀ := (h.2.2.2 i).1
lemma AgreesAt.pV2G (h : AgreesAt t₀ X Y) (i) : X.pV2G i t₀ = Y.pV2G i t₀ := (h.2.2.2 i).2.1
lemma AgreesAt.pETs (h : AgreesAt t₀ X Y) (i) : X.pETs i t₀ = Y.pETs i t₀ := (h.2.2.2 i).2.2.1
lemma AgreesAt.pETb (h : AgreesAt t₀ X Y) (i) : X.pETb i t₀ = Y.pETb i t₀ := (h.2.2.2 i).2.2.2.1
lemma AgreesAt.yBin (h : AgreesAt t₀ X Y) (i) : X.yBin i t₀ = Y.yBin i t₀ := (h.2.2.2 i).2.2.2.2

end AgreesAtProjections

/-- Extensionality from slotwise decision agreement: if `AgreesAt t₀ X Y` holds at every slot
`t₀ : Fin H`, then `X = Y`. -/
theorem ext_of_forall_agreesAt {X Y : StackingVars I N H}
    (h : ∀ t₀ : Fin H, AgreesAt t₀ X Y) : X = Y :=
  StackingVars.ext
    (CommunityVars.ext (funext₂ fun u t ↦ (h t).pEVc u) (funext₂ fun u t ↦ (h t).pEVd u)
      (funext₂ fun u t ↦ (h t).bEV u) (funext₂ fun u t ↦ (h t).xBin u)
      (funext₂ fun i t ↦ (h t).pEVEx i) (funext₂ fun i t ↦ (h t).pAC i)
      (funext₂ fun i t ↦ (h t).tInB i) (funext₂ fun i t ↦ (h t).pRenew i)
      (funext₂ fun i t ↦ (h t).pGrid i) (funext₂ fun i t ↦ (h t).pRcEx i))
    (FeederVars.ext (funext₂ fun k t ↦ (h t).pFlow k) (funext₂ fun k t ↦ (h t).qFlow k)
      (funext₂ fun k t ↦ (h t).voltage k))
    (funext₂ fun i t ↦ (h t).pV2B i) (funext₂ fun i t ↦ (h t).pV2G i)
    (funext₂ fun i t ↦ (h t).pETs i) (funext₂ fun i t ↦ (h t).pETb i)
    (funext₂ fun i t ↦ (h t).yBin i)

private lemma isClosed_slotEq {α : Type*} (f : StackingVars I N H → α → Fin H → ℝ)
    (hf : Continuous f) (a : α) (t₀ : Fin H) (c : ℝ) :
    IsClosed {X : StackingVars I N H | f X a t₀ = c} :=
  isClosed_eq ((continuous_apply t₀).comp ((continuous_apply a).comp hf)) continuous_const

private lemma isClosed_forall {α ι : Type*} [TopologicalSpace α] (P : ι → α → Prop)
    (hP : ∀ i, IsClosed {x : α | P i x}) : IsClosed {x : α | ∀ i, P i x} := by
  simpa [Set.ofPred_forall] using isClosed_iInter hP

private lemma isClosed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} := hP.inter hQ

/-- Closedness of the single-slot agreement slice `{X | AgreesAt t₀ X Y}`. -/
theorem isClosed_agreesAt (t₀ : Fin H) (Y : StackingVars I N H) :
    IsClosed {X : StackingVars I N H | AgreesAt t₀ X Y} := by
  let cl {α : Type} (f : StackingVars I N H → α → Fin H → ℝ) (hf : Continuous f) (a : α)
      (c : ℝ) := isClosed_slotEq f hf a t₀ c
  simp only [agreesAt_iff]
  refine isClosed_and (α := StackingVars I N H) ?_ (isClosed_and (α := StackingVars I N H) ?_
    (isClosed_and (α := StackingVars I N H) ?_ ?_))
  · refine isClosed_forall _ fun u ↦ isClosed_and (cl (fun X ↦ X.comm.pEVc) continuous_pEVc u _)
      (isClosed_and (cl (fun X ↦ X.comm.pEVd) continuous_pEVd u _) (isClosed_and
        (cl (fun X ↦ X.comm.bEV) continuous_bEV u _)
        (cl (fun X ↦ X.comm.xBin) continuous_xBin u _)))
  · refine isClosed_forall _ fun i ↦ isClosed_and (cl (fun X ↦ X.comm.pEVEx) continuous_pEVEx i _)
      (isClosed_and (cl (fun X ↦ X.comm.pAC) continuous_pAC i _) (isClosed_and
        (cl (fun X ↦ X.comm.tInB) continuous_tInB i _) (isClosed_and
        (cl (fun X ↦ X.comm.pRenew) continuous_pRenew i _) (isClosed_and
        (cl (fun X ↦ X.comm.pGrid) continuous_pGrid i _)
        (cl (fun X ↦ X.comm.pRcEx) continuous_pRcEx i _)))))
  · refine isClosed_forall _ fun k ↦ isClosed_and (cl (fun X ↦ X.feeder.pFlow) continuous_pFlow k _)
      (isClosed_and (cl (fun X ↦ X.feeder.qFlow) continuous_qFlow k _)
        (cl (fun X ↦ X.feeder.voltage) continuous_voltage k _))
  · refine isClosed_forall _ fun i ↦ isClosed_and (cl (fun X ↦ X.pV2B) continuous_pV2B i _)
      (isClosed_and (cl (fun X ↦ X.pV2G) continuous_pV2G i _) (isClosed_and
        (cl (fun X ↦ X.pETs) continuous_pETs i _) (isClosed_and
        (cl (fun X ↦ X.pETb) continuous_pETb i _) (cl (fun X ↦ X.yBin) continuous_yBin i _))))

private lemma convex_comb_eq {a b x₁ x₂ c : ℝ} (hab : a + b = 1)
    (h₁ : x₁ = c) (h₂ : x₂ = c) : a * x₁ + b * x₂ = c := by rw [h₁, h₂]; linear_combination c * hab

/-- Convexity of the single-slot agreement slice `{X | AgreesAt t₀ X Y}`. -/
theorem convex_agreesAt (t₀ : Fin H) (Y : StackingVars I N H) :
    Convex ℝ {X : StackingVars I N H | AgreesAt t₀ X Y} := by
  rintro X₁ hX₁ X₂ hX₂ a b _ _ hab; rw [Set.mem_ofPred_eq, agreesAt_iff] at hX₁ hX₂ ⊢
  refine ⟨fun u ↦ let ⟨a1, a2, a3, a4⟩ := hX₁.1 u; let ⟨b1, b2, b3, b4⟩ := hX₂.1 u
      ⟨convex_comb_eq hab a1 b1, convex_comb_eq hab a2 b2,
        convex_comb_eq hab a3 b3, convex_comb_eq hab a4 b4⟩,
    fun i ↦ let ⟨a1, a2, a3, a4, a5, a6⟩ := hX₁.2.1 i; let ⟨b1, b2, b3, b4, b5, b6⟩ := hX₂.2.1 i
      ⟨convex_comb_eq hab a1 b1, convex_comb_eq hab a2 b2, convex_comb_eq hab a3 b3,
        convex_comb_eq hab a4 b4, convex_comb_eq hab a5 b5, convex_comb_eq hab a6 b6⟩,
    fun k ↦ let ⟨a1, a2, a3⟩ := hX₁.2.2.1 k; let ⟨b1, b2, b3⟩ := hX₂.2.2.1 k
      ⟨convex_comb_eq hab a1 b1, convex_comb_eq hab a2 b2, convex_comb_eq hab a3 b3⟩,
    fun i ↦ let ⟨a1, a2, a3, a4, a5⟩ := hX₁.2.2.2 i; let ⟨b1, b2, b3, b4, b5⟩ := hX₂.2.2.2 i
      ⟨convex_comb_eq hab a1 b1, convex_comb_eq hab a2 b2, convex_comb_eq hab a3 b3,
        convex_comb_eq hab a4 b4, convex_comb_eq hab a5 b5⟩⟩

/-- Strict-prefix agreement between decision vectors `X` and `Y` across `s < t₀`. -/
def AgreesBefore (t₀ : Fin H) (X Y : StackingVars I N H) : Prop := ∀ s < t₀, AgreesAt s X Y

lemma agreesBefore_def (t₀ : Fin H) (X Y : StackingVars I N H) :
    AgreesBefore t₀ X Y = (∀ s : Fin H, s < t₀ → AgreesAt s X Y) := rfl
@[simp, grind =]
lemma agreesBefore_iff (t₀ : Fin H) (X Y : StackingVars I N H) :
    AgreesBefore t₀ X Y ↔ ∀ s : Fin H, s < t₀ → AgreesAt s X Y := Iff.rfl
lemma agreesBefore_refl (t₀ : Fin H) (X : StackingVars I N H) : AgreesBefore t₀ X X :=
  fun s _ ↦ agreesAt_refl s X
lemma agreesBefore_symm {t₀ : Fin H} {X Y : StackingVars I N H} (h : AgreesBefore t₀ X Y) :
    AgreesBefore t₀ Y X := fun s hs ↦ agreesAt_symm (h s hs)
lemma agreesBefore_trans {t₀ : Fin H} {X Y Z : StackingVars I N H}
    (hXY : AgreesBefore t₀ X Y) (hYZ : AgreesBefore t₀ Y Z) : AgreesBefore t₀ X Z :=
  fun s hs ↦ agreesAt_trans (hXY s hs) (hYZ s hs)
lemma agreesBefore_zero [NeZero H] (X Y : StackingVars I N H) : AgreesBefore 0 X Y :=
  fun s hs ↦ absurd hs (not_lt.mpr (Fin.zero_le s))
lemma AgreesBefore.agreesAt_of_lt {t₀ s : Fin H} {X Y : StackingVars I N H}
    (h : AgreesBefore t₀ X Y) (hs : s < t₀) : AgreesAt s X Y := h s hs
lemma AgreesBefore.mono {t₁ t₀ : Fin H} (hle : t₁ ≤ t₀) {X Y : StackingVars I N H}
    (h : AgreesBefore t₀ X Y) : AgreesBefore t₁ X Y := fun s hs ↦ h s (lt_of_lt_of_le hs hle)
lemma agreesBefore_succ_of_lt {t₀ : Fin H} {X Y : StackingVars I N H}
    (hpre : AgreesBefore t₀ X Y) (hat : AgreesAt t₀ X Y) (hnext : t₀.val + 1 < H) :
    AgreesBefore ⟨t₀.val + 1, hnext⟩ X Y := fun s hs ↦
  (lt_or_eq_of_le (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hs)))).elim
    (hpre s) (fun heq ↦ heq ▸ hat)

/-- Closedness of the strict-prefix agreement slice `{X | AgreesBefore t₀ X Y}`. -/
theorem isClosed_agreesBefore (t₀ : Fin H) (Y : StackingVars I N H) :
    IsClosed {X : StackingVars I N H | AgreesBefore t₀ X Y} := by
  have heq : {X : StackingVars I N H | AgreesBefore t₀ X Y} =
      ⋂ (s : Fin H), ⋂ (_ : s < t₀), {X : StackingVars I N H | AgreesAt s X Y} := by
    ext X; simp [agreesBefore_iff]
  rw [heq]; exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_agreesAt s Y

/-- Convexity of the strict-prefix agreement slice `{X | AgreesBefore t₀ X Y}`. -/
theorem convex_agreesBefore (t₀ : Fin H) (Y : StackingVars I N H) :
    Convex ℝ {X : StackingVars I N H | AgreesBefore t₀ X Y} := by
  rintro X₁ hX₁ X₂ hX₂ a b ha hb hab; rw [Set.mem_ofPred_eq, agreesBefore_iff] at hX₁ hX₂ ⊢
  exact fun s hs ↦ convex_agreesAt s Y (hX₁ s hs) (hX₂ s hs) ha hb hab

/-- Agreement on all time-invariant static parameters between `S₁` and `S₂` (community, EVPL,
HVAC, tariff, distribution feeder, V2X capacity, and Big-$M$ parameters). -/
def AgreesStaticParams (S₁ S₂ : StackingParams I N H) : Prop :=
  S₁.comm.dt = S₂.comm.dt ∧ S₁.comm.evGroup = S₂.comm.evGroup ∧ S₁.comm.minSoc = S₂.comm.minSoc ∧
  S₁.comm.maxSoc = S₂.comm.maxSoc ∧ S₁.comm.maxCharge = S₂.comm.maxCharge ∧
  S₁.comm.maxDischarge = S₂.comm.maxDischarge ∧ S₁.comm.chargeEff = S₂.comm.chargeEff ∧
  S₁.comm.dischargeEff = S₂.comm.dischargeEff ∧ S₁.comm.alphaB = S₂.comm.alphaB ∧
  S₁.comm.initTemp = S₂.comm.initTemp ∧ S₁.comm.prefTemp = S₂.comm.prefTemp ∧
  S₁.comm.capAC = S₂.comm.capAC ∧ S₁.comm.resAC = S₂.comm.resAC ∧ S₁.comm.modeAC = S₂.comm.modeAC ∧
  S₁.comm.minAC = S₂.comm.minAC ∧ S₁.comm.maxAC = S₂.comm.maxAC ∧ S₁.comm.betaAC = S₂.comm.betaAC ∧
  S₁.comm.minTemp = S₂.comm.minTemp ∧ S₁.comm.maxTemp = S₂.comm.maxTemp ∧
  S₁.comm.maxGrid = S₂.comm.maxGrid ∧ S₁.comm.tptEnergyPrice = S₂.comm.tptEnergyPrice ∧
  S₁.comm.tptPeakPrice = S₂.comm.tptPeakPrice ∧ S₁.feeder.branchR = S₂.feeder.branchR ∧
  S₁.feeder.branchX = S₂.feeder.branchX ∧ S₁.feeder.minP = S₂.feeder.minP ∧
  S₁.feeder.maxP = S₂.feeder.maxP ∧ S₁.feeder.minQ = S₂.feeder.minQ ∧
  S₁.feeder.maxQ = S₂.feeder.maxQ ∧ S₁.feeder.minV = S₂.feeder.minV ∧
  S₁.feeder.maxV = S₂.feeder.maxV ∧ S₁.maxV2B = S₂.maxV2B ∧ S₁.maxV2G = S₂.maxV2G ∧
  S₁.maxETs = S₂.maxETs ∧ S₁.maxETb = S₂.maxETb ∧ S₁.bigM = S₂.bigM

lemma agreesStaticParams_def (S₁ S₂ : StackingParams I N H) : AgreesStaticParams S₁ S₂ =
    (S₁.comm.dt = S₂.comm.dt ∧ S₁.comm.evGroup = S₂.comm.evGroup ∧ S₁.comm.minSoc = S₂.comm.minSoc
    ∧ S₁.comm.maxSoc = S₂.comm.maxSoc ∧ S₁.comm.maxCharge = S₂.comm.maxCharge ∧
    S₁.comm.maxDischarge = S₂.comm.maxDischarge ∧ S₁.comm.chargeEff = S₂.comm.chargeEff ∧
    S₁.comm.dischargeEff = S₂.comm.dischargeEff ∧ S₁.comm.alphaB = S₂.comm.alphaB ∧
    S₁.comm.initTemp = S₂.comm.initTemp ∧ S₁.comm.prefTemp = S₂.comm.prefTemp ∧
    S₁.comm.capAC = S₂.comm.capAC ∧ S₁.comm.resAC = S₂.comm.resAC ∧ S₁.comm.modeAC = S₂.comm.modeAC
    ∧ S₁.comm.minAC = S₂.comm.minAC ∧ S₁.comm.maxAC = S₂.comm.maxAC ∧
    S₁.comm.betaAC = S₂.comm.betaAC ∧ S₁.comm.minTemp = S₂.comm.minTemp ∧
    S₁.comm.maxTemp = S₂.comm.maxTemp ∧ S₁.comm.maxGrid = S₂.comm.maxGrid ∧
    S₁.comm.tptEnergyPrice = S₂.comm.tptEnergyPrice ∧ S₁.comm.tptPeakPrice = S₂.comm.tptPeakPrice ∧
    S₁.feeder.branchR = S₂.feeder.branchR ∧ S₁.feeder.branchX = S₂.feeder.branchX ∧
    S₁.feeder.minP = S₂.feeder.minP ∧ S₁.feeder.maxP = S₂.feeder.maxP ∧
    S₁.feeder.minQ = S₂.feeder.minQ ∧ S₁.feeder.maxQ = S₂.feeder.maxQ ∧
    S₁.feeder.minV = S₂.feeder.minV ∧ S₁.feeder.maxV = S₂.feeder.maxV ∧ S₁.maxV2B = S₂.maxV2B ∧
    S₁.maxV2G = S₂.maxV2G ∧ S₁.maxETs = S₂.maxETs ∧ S₁.maxETb = S₂.maxETb ∧
    S₁.bigM = S₂.bigM) := rfl

@[simp, grind =]
lemma agreesStaticParams_iff (S₁ S₂ : StackingParams I N H) : AgreesStaticParams S₁ S₂ ↔
    S₁.comm.dt = S₂.comm.dt ∧ S₁.comm.evGroup = S₂.comm.evGroup ∧ S₁.comm.minSoc = S₂.comm.minSoc ∧
    S₁.comm.maxSoc = S₂.comm.maxSoc ∧ S₁.comm.maxCharge = S₂.comm.maxCharge ∧
    S₁.comm.maxDischarge = S₂.comm.maxDischarge ∧ S₁.comm.chargeEff = S₂.comm.chargeEff ∧
    S₁.comm.dischargeEff = S₂.comm.dischargeEff ∧ S₁.comm.alphaB = S₂.comm.alphaB ∧
    S₁.comm.initTemp = S₂.comm.initTemp ∧ S₁.comm.prefTemp = S₂.comm.prefTemp ∧
    S₁.comm.capAC = S₂.comm.capAC ∧ S₁.comm.resAC = S₂.comm.resAC ∧ S₁.comm.modeAC = S₂.comm.modeAC
    ∧ S₁.comm.minAC = S₂.comm.minAC ∧ S₁.comm.maxAC = S₂.comm.maxAC ∧
    S₁.comm.betaAC = S₂.comm.betaAC ∧ S₁.comm.minTemp = S₂.comm.minTemp ∧
    S₁.comm.maxTemp = S₂.comm.maxTemp ∧ S₁.comm.maxGrid = S₂.comm.maxGrid ∧
    S₁.comm.tptEnergyPrice = S₂.comm.tptEnergyPrice ∧ S₁.comm.tptPeakPrice = S₂.comm.tptPeakPrice ∧
    S₁.feeder.branchR = S₂.feeder.branchR ∧ S₁.feeder.branchX = S₂.feeder.branchX ∧
    S₁.feeder.minP = S₂.feeder.minP ∧ S₁.feeder.maxP = S₂.feeder.maxP ∧
    S₁.feeder.minQ = S₂.feeder.minQ ∧ S₁.feeder.maxQ = S₂.feeder.maxQ ∧
    S₁.feeder.minV = S₂.feeder.minV ∧ S₁.feeder.maxV = S₂.feeder.maxV ∧ S₁.maxV2B = S₂.maxV2B ∧
    S₁.maxV2G = S₂.maxV2G ∧ S₁.maxETs = S₂.maxETs ∧ S₁.maxETb = S₂.maxETb ∧
    S₁.bigM = S₂.bigM := Iff.rfl

lemma agreesStaticParams_refl (S : StackingParams I N H) : AgreesStaticParams S S := by
  simp [agreesStaticParams_iff]

lemma agreesStaticParams_symm {S₁ S₂ : StackingParams I N H} (h : AgreesStaticParams S₁ S₂) :
    AgreesStaticParams S₂ S₁ := by
  rw [agreesStaticParams_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm,
    h11.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h17.symm, h18.symm, h19.symm,
    h20.symm, h21.symm, h22.symm, h23.symm, h24.symm, h25.symm, h26.symm, h27.symm, h28.symm,
    h29.symm, h30.symm, h31.symm, h32.symm, h33.symm, h34.symm, h35.symm⟩

lemma agreesStaticParams_trans {S₁ S₂ S₃ : StackingParams I N H}
    (h12 : AgreesStaticParams S₁ S₂) (h23 : AgreesStaticParams S₂ S₃) :
    AgreesStaticParams S₁ S₃ := by
  rw [agreesStaticParams_iff] at h12 h23 ⊢
  rcases h12 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩
  rcases h23 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
    a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12, a13.trans b13,
    a14.trans b14, a15.trans b15, a16.trans b16, a17.trans b17, a18.trans b18, a19.trans b19,
    a20.trans b20, a21.trans b21, a22.trans b22, a23.trans b23, a24.trans b24, a25.trans b25,
    a26.trans b26, a27.trans b27, a28.trans b28, a29.trans b29, a30.trans b30, a31.trans b31,
    a32.trans b32, a33.trans b33, a34.trans b34, a35.trans b35⟩

/-- Parameter agreement up to time slot `t₀` between realized/forecasted parameter vectors `S₁`
and `S₂`: all static parameters agree, all time-varying exogenous profiles (`bdLoad`, `maxRenew`,
`touPrice`, `v2gPrice`, `etPrice`, `outTemp`, `qLoad`, `vSubstation`) agree on `s ≤ t₀`, and EV
parking attributes agree for all EVs arriving by `t₀`. -/
def AgreesParamsUpTo (t₀ : Fin H) (S₁ S₂ : StackingParams I N H) : Prop :=
  AgreesStaticParams S₁ S₂ ∧
  (∀ s ≤ t₀, (∀ i, S₁.comm.bdLoad i s = S₂.comm.bdLoad i s ∧
    S₁.comm.maxRenew i s = S₂.comm.maxRenew i s ∧ S₁.comm.outTemp i s = S₂.comm.outTemp i s ∧
    S₁.feeder.qLoad i s = S₂.feeder.qLoad i s) ∧ S₁.comm.touPrice s = S₂.comm.touPrice s ∧
    S₁.v2gPrice s = S₂.v2gPrice s ∧ S₁.etPrice s = S₂.etPrice s ∧
    S₁.feeder.vSubstation s = S₂.feeder.vSubstation s) ∧
  (∀ u, (S₁.comm.arrivalSlot u ≤ t₀ ↔ S₂.comm.arrivalSlot u ≤ t₀) ∧
    (S₁.comm.arrivalSlot u ≤ t₀ → S₁.comm.arrivalSlot u = S₂.comm.arrivalSlot u ∧
      S₁.comm.departureSlot u = S₂.comm.departureSlot u ∧
      S₁.comm.initSoc u = S₂.comm.initSoc u ∧ S₁.comm.desSoc u = S₂.comm.desSoc u))

lemma agreesParamsUpTo_def (t₀ : Fin H) (S₁ S₂ : StackingParams I N H) :
    AgreesParamsUpTo t₀ S₁ S₂ = (AgreesStaticParams S₁ S₂ ∧
      (∀ s ≤ t₀, (∀ i, S₁.comm.bdLoad i s = S₂.comm.bdLoad i s ∧
        S₁.comm.maxRenew i s = S₂.comm.maxRenew i s ∧ S₁.comm.outTemp i s = S₂.comm.outTemp i s ∧
        S₁.feeder.qLoad i s = S₂.feeder.qLoad i s) ∧ S₁.comm.touPrice s = S₂.comm.touPrice s ∧
        S₁.v2gPrice s = S₂.v2gPrice s ∧ S₁.etPrice s = S₂.etPrice s ∧
        S₁.feeder.vSubstation s = S₂.feeder.vSubstation s) ∧
      (∀ u, (S₁.comm.arrivalSlot u ≤ t₀ ↔ S₂.comm.arrivalSlot u ≤ t₀) ∧
        (S₁.comm.arrivalSlot u ≤ t₀ → S₁.comm.arrivalSlot u = S₂.comm.arrivalSlot u ∧
          S₁.comm.departureSlot u = S₂.comm.departureSlot u ∧
          S₁.comm.initSoc u = S₂.comm.initSoc u ∧ S₁.comm.desSoc u = S₂.comm.desSoc u))) := rfl

@[simp, grind =]
lemma agreesParamsUpTo_iff (t₀ : Fin H) (S₁ S₂ : StackingParams I N H) :
    AgreesParamsUpTo t₀ S₁ S₂ ↔ AgreesStaticParams S₁ S₂ ∧
      (∀ s ≤ t₀, (∀ i, S₁.comm.bdLoad i s = S₂.comm.bdLoad i s ∧
        S₁.comm.maxRenew i s = S₂.comm.maxRenew i s ∧ S₁.comm.outTemp i s = S₂.comm.outTemp i s ∧
        S₁.feeder.qLoad i s = S₂.feeder.qLoad i s) ∧ S₁.comm.touPrice s = S₂.comm.touPrice s ∧
        S₁.v2gPrice s = S₂.v2gPrice s ∧ S₁.etPrice s = S₂.etPrice s ∧
        S₁.feeder.vSubstation s = S₂.feeder.vSubstation s) ∧
      (∀ u, (S₁.comm.arrivalSlot u ≤ t₀ ↔ S₂.comm.arrivalSlot u ≤ t₀) ∧
        (S₁.comm.arrivalSlot u ≤ t₀ → S₁.comm.arrivalSlot u = S₂.comm.arrivalSlot u ∧
          S₁.comm.departureSlot u = S₂.comm.departureSlot u ∧
          S₁.comm.initSoc u = S₂.comm.initSoc u ∧ S₁.comm.desSoc u = S₂.comm.desSoc u)) := Iff.rfl

lemma agreesParamsUpTo_refl (t₀ : Fin H) (S : StackingParams I N H) : AgreesParamsUpTo t₀ S S :=
  ⟨agreesStaticParams_refl S, fun _ _ ↦ by simp, fun _ ↦ ⟨Iff.rfl, fun _ ↦ by simp⟩⟩

lemma agreesParamsUpTo_symm {t₀ : Fin H} {S₁ S₂ : StackingParams I N H}
    (h : AgreesParamsUpTo t₀ S₁ S₂) : AgreesParamsUpTo t₀ S₂ S₁ := by
  rw [agreesParamsUpTo_iff] at h ⊢
  refine ⟨agreesStaticParams_symm h.1, fun s hs ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨hi, hp1, hp2, hp3, hp4⟩ := h.2.1 s hs
    exact ⟨fun i ↦ ⟨(hi i).1.symm, (hi i).2.1.symm, (hi i).2.2.1.symm, (hi i).2.2.2.symm⟩,
      hp1.symm, hp2.symm, hp3.symm, hp4.symm⟩
  · obtain ⟨hiff, himp⟩ := h.2.2 u
    exact ⟨hiff.symm, fun hu2 ↦ let ⟨ha, hd, hi, hd2⟩ := himp (hiff.mpr hu2)
      ⟨ha.symm, hd.symm, hi.symm, hd2.symm⟩⟩

lemma agreesParamsUpTo_trans {t₀ : Fin H} {S₁ S₂ S₃ : StackingParams I N H}
    (h12 : AgreesParamsUpTo t₀ S₁ S₂) (h23 : AgreesParamsUpTo t₀ S₂ S₃) :
    AgreesParamsUpTo t₀ S₁ S₃ := by
  rw [agreesParamsUpTo_iff] at h12 h23 ⊢
  refine ⟨agreesStaticParams_trans h12.1 h23.1, fun s hs ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨ai, ap1, ap2, ap3, ap4⟩ := h12.2.1 s hs
    obtain ⟨bi, bp1, bp2, bp3, bp4⟩ := h23.2.1 s hs
    exact ⟨fun i ↦ ⟨(ai i).1.trans (bi i).1, (ai i).2.1.trans (bi i).2.1,
      (ai i).2.2.1.trans (bi i).2.2.1, (ai i).2.2.2.trans (bi i).2.2.2⟩,
      ap1.trans bp1, ap2.trans bp2, ap3.trans bp3, ap4.trans bp4⟩
  · obtain ⟨aiff, aimp⟩ := h12.2.2 u; obtain ⟨biff, bimp⟩ := h23.2.2 u
    exact ⟨aiff.trans biff, fun hu1 ↦
      let ⟨aa, ad, ai, ades⟩ := aimp hu1; let ⟨ba, bd, bi, bdes⟩ := bimp (aiff.mp hu1)
      ⟨aa.trans ba, ad.trans bd, ai.trans bi, ades.trans bdes⟩⟩

lemma AgreesParamsUpTo.mono {t₁ t₀ : Fin H} (hle : t₁ ≤ t₀) {S₁ S₂ : StackingParams I N H}
    (h : AgreesParamsUpTo t₀ S₁ S₂) : AgreesParamsUpTo t₁ S₁ S₂ := by
  rw [agreesParamsUpTo_iff] at h ⊢
  refine ⟨h.1, fun s hs ↦ h.2.1 s (hs.trans hle), fun u ↦ ?_⟩
  obtain ⟨hiff, himp⟩ := h.2.2 u
  exact ⟨⟨fun hu1 ↦ (himp (hu1.trans hle)).1 ▸ hu1,
    fun hu2 ↦ (himp (hiff.mpr (hu2.trans hle))).1 ▸ hu2⟩, fun hu1 ↦ himp (hu1.trans hle)⟩

/-- At `Fin.last n`, `AgreesParamsUpTo` forces full equality `S₁ = S₂`. -/
theorem eq_of_agreesParamsUpTo_last {n : ℕ} {S₁ S₂ : StackingParams I N (n + 1)}
    (h : AgreesParamsUpTo (Fin.last n) S₁ S₂) : S₁ = S₂ := by
  rw [agreesParamsUpTo_iff, agreesStaticParams_iff] at h
  rcases h with ⟨⟨hdt, hevg, hminS, hmaxS, hmaxC, hmaxD, hce, hde, hab, hinT, hprT, hcap, hres,
    hmod, hminAC, hmaxAC, hbeta, hminT, hmaxT, hmaxG, htptE, htptP, hbr, hbx, hminP, hmaxP,
    hminQ, hmaxQ, hminV, hmaxV, hv2b, hv2g, hets, hetb, hM⟩, htv, hev⟩
  exact StackingParams.ext (CommunityParams.ext hdt hevg
    (funext fun u ↦ ((hev u).2 (Fin.le_last _)).1)
    (funext fun u ↦ ((hev u).2 (Fin.le_last _)).2.1)
    (funext fun u ↦ ((hev u).2 (Fin.le_last _)).2.2.1)
    (funext fun u ↦ ((hev u).2 (Fin.le_last _)).2.2.2) hminS hmaxS hmaxC hmaxD hce hde hab
    (funext₂ fun i s ↦ ((htv s (Fin.le_last s)).1 i).1)
    (funext₂ fun i s ↦ ((htv s (Fin.le_last s)).1 i).2.2.1) hinT hprT hcap hres hmod hminAC
    hmaxAC hbeta hminT hmaxT (funext₂ fun i s ↦ ((htv s (Fin.le_last s)).1 i).2.1) hmaxG
    (funext fun s ↦ (htv s (Fin.le_last s)).2.1) htptE htptP)
    (FeederParams.ext hbr hbx (funext₂ fun i s ↦ ((htv s (Fin.le_last s)).1 i).2.2.2)
      hminP hmaxP hminQ hmaxQ hminV hmaxV (funext fun s ↦ (htv s (Fin.le_last s)).2.2.2.2))
    hv2b hv2g hets hetb (funext fun s ↦ (htv s (Fin.le_last s)).2.2.1)
    (funext fun s ↦ (htv s (Fin.le_last s)).2.2.2.1) hM

/-- Per-slot TOU cost invariance under parameter agreement up to `t₀` and `AgreesAt s`. -/
theorem slotCostTOU_eq_of_agreesParamsUpTo_of_agreesAt {t₀ s : Fin H} (hs : s ≤ t₀)
    {S₁ S₂ : StackingParams I N H} (hS : AgreesParamsUpTo t₀ S₁ S₂)
    {X Y : StackingVars I N H} (hXY : AgreesAt s X Y) :
    slotCostTOU S₁ X s = slotCostTOU S₂ Y s := by
  rw [agreesParamsUpTo_iff, agreesStaticParams_iff] at hS
  rcases hS with ⟨⟨hdt, _, _, _, _, _, _, _, hab, _, hprT, _, _, _, _, _, hbeta, _⟩, htv, _⟩
  obtain ⟨_, htou, hv2g, _, _⟩ := htv s hs
  simp only [slotCostTOU_apply, gridCostAtTOU_apply, batteryDegradationCostAt_apply,
    discomfortCostAt_apply, v2gRevenueAt_apply]
  have hgrid : (∑ i : Fin I, S₁.comm.touPrice s * X.comm.pGrid i s * S₁.comm.dt) =
      ∑ i : Fin I, S₂.comm.touPrice s * Y.comm.pGrid i s * S₂.comm.dt :=
    Finset.sum_congr rfl fun i _ ↦ by rw [htou, hXY.pGrid i, hdt]
  have hbat : S₁.comm.alphaB * ∑ u : Fin N, ((X.comm.pEVd u s * S₁.comm.dt) ^ 2 +
      (X.comm.pEVc u s * S₁.comm.dt) ^ 2) = S₂.comm.alphaB * ∑ u : Fin N,
      ((Y.comm.pEVd u s * S₂.comm.dt) ^ 2 + (Y.comm.pEVc u s * S₂.comm.dt) ^ 2) := by
    rw [hab]; congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [hXY.pEVd u, hXY.pEVc u, hdt]
  have hdisc : (∑ i : Fin I, S₁.comm.betaAC i * (X.comm.tInB i s - S₁.comm.prefTemp i) ^ 2) =
      ∑ i : Fin I, S₂.comm.betaAC i * (Y.comm.tInB i s - S₂.comm.prefTemp i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hbeta i, hXY.tInB i, congrFun hprT i]
  have hv2g_sum : (∑ i : Fin I, S₁.v2gPrice s * X.pV2G i s * S₁.comm.dt) =
      ∑ i : Fin I, S₂.v2gPrice s * Y.pV2G i s * S₂.comm.dt :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hv2g, hXY.pV2G i, hdt]
  rw [hgrid, hbat, hdisc, hv2g_sum]

/-- Per-slot TOU cost depends only on the decision vector at that slot. -/
lemma slotCostTOU_eq_of_agreesAt (S : StackingParams I N H) {s : Fin H} {X Y : StackingVars I N H}
    (hXY : AgreesAt s X Y) : slotCostTOU S X s = slotCostTOU S Y s :=
  slotCostTOU_eq_of_agreesParamsUpTo_of_agreesAt le_rfl (agreesParamsUpTo_refl s S) hXY

end CausalAgreement

/-! ### Shrinking-window subproblem (`S1` at `t₀`), Bellman tail decomposition, and attainment -/

section SubproblemS1

variable {I N H : ℕ}

/-- Prefix-fixed feasible set for `S1` at slot `t₀` (`IsVSFeasible S` agreeing on `s < t₀`). -/
def prefixFixedSet (S : StackingParams I N H) (X_hist : StackingVars I N H) (t₀ : Fin H) :
    Set (StackingVars I N H) := {X | IsVSFeasible S X ∧ AgreesBefore t₀ X X_hist}
lemma prefixFixedSet_def (S : StackingParams I N H) (X_hist : StackingVars I N H) (t₀ : Fin H) :
    prefixFixedSet S X_hist t₀ = {X | IsVSFeasible S X ∧ AgreesBefore t₀ X X_hist} := rfl
@[simp, grind =]
lemma mem_prefixFixedSet_iff (S : StackingParams I N H) (X_hist X : StackingVars I N H)
    (t₀ : Fin H) : X ∈ prefixFixedSet S X_hist t₀ ↔ IsVSFeasible S X ∧ AgreesBefore t₀ X X_hist :=
  Iff.rfl

/-- V2B-priority-coupled prefix-fixed feasible set for `S1` at slot `t₀`. -/
def coupledPrefixFixedSet (S : StackingParams I N H) (X_hist : StackingVars I N H) (t₀ : Fin H) :
    Set (StackingVars I N H) := {X | IsVSCoupledFeasible S X ∧ AgreesBefore t₀ X X_hist}
lemma coupledPrefixFixedSet_def (S : StackingParams I N H) (X_hist : StackingVars I N H)
    (t₀ : Fin H) : coupledPrefixFixedSet S X_hist t₀ =
      {X | IsVSCoupledFeasible S X ∧ AgreesBefore t₀ X X_hist} := rfl
@[simp, grind =]
lemma mem_coupledPrefixFixedSet_iff (S : StackingParams I N H) (X_hist X : StackingVars I N H)
    (t₀ : Fin H) : X ∈ coupledPrefixFixedSet S X_hist t₀ ↔
      IsVSCoupledFeasible S X ∧ AgreesBefore t₀ X X_hist := Iff.rfl
lemma coupledPrefixFixedSet_subset_prefixFixedSet (S : StackingParams I N H)
    (X_hist : StackingVars I N H) (t₀ : Fin H) :
    coupledPrefixFixedSet S X_hist t₀ ⊆ prefixFixedSet S X_hist t₀ := fun _ h ↦ ⟨h.1.1, h.2⟩
@[simp] lemma prefixFixedSet_zero [NeZero H] (S : StackingParams I N H)
    (X_hist : StackingVars I N H) : prefixFixedSet S X_hist 0 = {X | IsVSFeasible S X} := by
  ext X; simp
@[simp] lemma coupledPrefixFixedSet_zero [NeZero H] (S : StackingParams I N H)
    (X_hist : StackingVars I N H) :
    coupledPrefixFixedSet S X_hist 0 = {X | IsVSCoupledFeasible S X} := by ext X; simp

/-- Shrinking-window TOU objective cost `\sum_{t \in \mathcal{H}_{t_0}} C_{\mathrm{total}}^t`. -/
def shrinkingCostTOU (S : StackingParams I N H) (X : StackingVars I N H) (t₀ : Fin H) : ℝ :=
  ∑ t ∈ shrinkingWindow H t₀, slotCostTOU S X t
lemma shrinkingCostTOU_def (S : StackingParams I N H) (X : StackingVars I N H) (t₀ : Fin H) :
    shrinkingCostTOU S X t₀ = ∑ t ∈ shrinkingWindow H t₀, slotCostTOU S X t := rfl
@[simp, grind =]
lemma shrinkingCostTOU_apply (S : StackingParams I N H) (X : StackingVars I N H) (t₀ : Fin H) :
    shrinkingCostTOU S X t₀ = ∑ t ∈ shrinkingWindow H t₀, slotCostTOU S X t := rfl
lemma shrinkingCostTOU_zero [NeZero H] (S : StackingParams I N H)
    (X : StackingVars I N H) : shrinkingCostTOU S X 0 = horizonCostTOU S X := by
  rw [shrinkingCostTOU_apply, shrinkingWindow_zero, horizonCostTOU_apply]

/-- Continuity of the shrinking-window TOU objective `X ↦ shrinkingCostTOU S X t₀`. -/
theorem continuous_shrinkingCostTOU (S : StackingParams I N H) (t₀ : Fin H) :
    Continuous fun X : StackingVars I N H ↦ shrinkingCostTOU S X t₀ := by
  have hdef : (fun X : StackingVars I N H ↦ shrinkingCostTOU S X t₀) =
      fun X ↦ ∑ t ∈ shrinkingWindow H t₀, slotCostTOU S X t :=
    funext (shrinkingCostTOU_apply S · t₀)
  rw [hdef]; exact continuous_finsetSum (shrinkingWindow H t₀) fun t _ ↦ continuous_slotCostTOU S t

/-- Exact Bellman tail decomposition of `horizonCostTOU S X` for `X` agreeing on `t < t₀`. -/
theorem horizonCostTOU_eq_prefix_add_shrinkingCostTOU_of_agreesBefore (S : StackingParams I N H)
    {X_hist X : StackingVars I N H} {t₀ : Fin H} (hpre : AgreesBefore t₀ X X_hist) :
    horizonCostTOU S X =
      (∑ t : Fin H with t < t₀, slotCostTOU S X_hist t) + shrinkingCostTOU S X t₀ := by
  rw [horizonCostTOU_apply, shrinkingCostTOU_apply, ← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun t : Fin H ↦ t < t₀) (f := fun t ↦ slotCostTOU S X t),
    Finset.sum_congr rfl fun t ht ↦ slotCostTOU_eq_of_agreesAt S
      (hpre.agreesAt_of_lt (Finset.mem_filter.mp ht).2)]
  congr 1; congr 1; ext t; simp [mem_shrinkingWindow_iff, not_lt]

/-- Exact Bellman tail decomposition on `prefixFixedSet S X_hist t₀`. -/
theorem horizonCostTOU_eq_prefix_add_shrinkingCostTOU (S : StackingParams I N H)
    {X_hist X : StackingVars I N H} {t₀ : Fin H} (hX : X ∈ prefixFixedSet S X_hist t₀) :
    horizonCostTOU S X =
      (∑ t : Fin H with t < t₀, slotCostTOU S X_hist t) + shrinkingCostTOU S X t₀ :=
  horizonCostTOU_eq_prefix_add_shrinkingCostTOU_of_agreesBefore S hX.2

private lemma isMinOn_horizonCostTOU_iff_aux (S : StackingParams I N H)
    {X_hist X : StackingVars I N H} {t₀ : Fin H} {F : Set (StackingVars I N H)}
    (hsub : ∀ Y ∈ F, AgreesBefore t₀ Y X_hist) (hX : X ∈ F) :
    IsMinOn (horizonCostTOU S) F X ↔ IsMinOn (fun Y ↦ shrinkingCostTOU S Y t₀) F X := by
  constructor <;> intro hmin Y hY
  · have hle : horizonCostTOU S X ≤ horizonCostTOU S Y := hmin hY
    rw [horizonCostTOU_eq_prefix_add_shrinkingCostTOU_of_agreesBefore S (hsub X hX),
      horizonCostTOU_eq_prefix_add_shrinkingCostTOU_of_agreesBefore S (hsub Y hY)] at hle
    exact le_of_add_le_add_left hle
  · have hle : shrinkingCostTOU S X t₀ ≤ shrinkingCostTOU S Y t₀ := hmin hY
    change horizonCostTOU S X ≤ horizonCostTOU S Y
    rw [horizonCostTOU_eq_prefix_add_shrinkingCostTOU_of_agreesBefore S (hsub X hX),
      horizonCostTOU_eq_prefix_add_shrinkingCostTOU_of_agreesBefore S (hsub Y hY)]
    exact add_le_add le_rfl hle

/-- Bellman optimality equivalence between `horizonCostTOU` and `shrinkingCostTOU`. -/
theorem isMinOn_horizonCostTOU_iff_shrinkingCostTOU (S : StackingParams I N H)
    {X_hist X : StackingVars I N H} {t₀ : Fin H} (hX : X ∈ prefixFixedSet S X_hist t₀) :
    IsMinOn (horizonCostTOU S) (prefixFixedSet S X_hist t₀) X ↔
      IsMinOn (fun Y ↦ shrinkingCostTOU S Y t₀) (prefixFixedSet S X_hist t₀) X :=
  isMinOn_horizonCostTOU_iff_aux S (fun _ h ↦ h.2) hX

/-- Coupled Bellman optimality equivalence on `coupledPrefixFixedSet S X_hist t₀`. -/
theorem isMinOn_horizonCostTOU_iff_shrinkingCostTOU_coupled (S : StackingParams I N H)
    {X_hist X : StackingVars I N H} {t₀ : Fin H} (hX : X ∈ coupledPrefixFixedSet S X_hist t₀) :
    IsMinOn (horizonCostTOU S) (coupledPrefixFixedSet S X_hist t₀) X ↔
      IsMinOn (fun Y ↦ shrinkingCostTOU S Y t₀) (coupledPrefixFixedSet S X_hist t₀) X :=
  isMinOn_horizonCostTOU_iff_aux S (fun _ h ↦ h.2) hX

/-- Closedness of the prefix-fixed `S1` feasible set `prefixFixedSet S X_hist t₀`. -/
theorem isClosed_prefixFixedSet (S : StackingParams I N H) (X_hist : StackingVars I N H)
    (t₀ : Fin H) : IsClosed (prefixFixedSet S X_hist t₀) :=
  (isClosed_vsFeasible S).inter (isClosed_agreesBefore t₀ X_hist)

/-- Closedness of the coupled prefix-fixed feasible set `coupledPrefixFixedSet S X_hist t₀`. -/
theorem isClosed_coupledPrefixFixedSet {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (X_hist : StackingVars I N H) (t₀ : Fin H) : IsClosed (coupledPrefixFixedSet S X_hist t₀) :=
  (isClosed_vsCoupledFeasible hS).inter (isClosed_agreesBefore t₀ X_hist)

/-- Compactness of the prefix-fixed `S1` feasible set `prefixFixedSet S X_hist t₀`. -/
theorem isCompact_prefixFixedSet {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (X_hist : StackingVars I N H) (t₀ : Fin H) : IsCompact (prefixFixedSet S X_hist t₀) :=
  (isCompact_vsFeasible hS).of_isClosed_subset (isClosed_prefixFixedSet S X_hist t₀) fun _ h ↦ h.1

/-- Compactness of the coupled prefix-fixed feasible set `coupledPrefixFixedSet S X_hist t₀`. -/
theorem isCompact_coupledPrefixFixedSet {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (X_hist : StackingVars I N H) (t₀ : Fin H) : IsCompact (coupledPrefixFixedSet S X_hist t₀) :=
  (isCompact_vsCoupledFeasible hS).of_isClosed_subset
    (isClosed_coupledPrefixFixedSet hS X_hist t₀) fun _ h ↦ h.1

/-- Global MIQP minimum attainment for the shrinking-window TOU subproblem `S1` at `t₀`. -/
theorem exists_isMinOn_rhoStep_TOU {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (X_hist : StackingVars I N H) (t₀ : Fin H) (hne : (prefixFixedSet S X_hist t₀).Nonempty) :
    ∃ X, X ∈ prefixFixedSet S X_hist t₀ ∧
      IsMinOn (fun Y ↦ shrinkingCostTOU S Y t₀) (prefixFixedSet S X_hist t₀) X :=
  (isCompact_prefixFixedSet hS X_hist t₀).exists_isMinOn hne
    (continuous_shrinkingCostTOU S t₀).continuousOn

/-- Global MIQP minimum attainment for the shrinking-window TPT subproblem `S1` at `t₀`. -/
theorem exists_isMinOn_rhoStep_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (X_hist : StackingVars I N H) (t₀ : Fin H)
    (hne : (prefixFixedSet S X_hist t₀).Nonempty) : ∃ X, X ∈ prefixFixedSet S X_hist t₀ ∧
      IsMinOn (horizonCostTPT S) (prefixFixedSet S X_hist t₀) X :=
  (isCompact_prefixFixedSet hS X_hist t₀).exists_isMinOn hne
    (continuous_horizonCostTPT S).continuousOn

/-- Global minimum attainment on `coupledPrefixFixedSet` for the shrinking-window TOU objective. -/
theorem exists_isMinOn_coupled_rhoStep_TOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (X_hist : StackingVars I N H) (t₀ : Fin H)
    (hne : (coupledPrefixFixedSet S X_hist t₀).Nonempty) : ∃ X,
      X ∈ coupledPrefixFixedSet S X_hist t₀ ∧
      IsMinOn (fun Y ↦ shrinkingCostTOU S Y t₀) (coupledPrefixFixedSet S X_hist t₀) X :=
  (isCompact_coupledPrefixFixedSet hS X_hist t₀).exists_isMinOn hne
    (continuous_shrinkingCostTOU S t₀).continuousOn

/-- Global minimum attainment on `coupledPrefixFixedSet` for the TPT objective. -/
theorem exists_isMinOn_coupled_rhoStep_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (X_hist : StackingVars I N H) (t₀ : Fin H)
    (hne : (coupledPrefixFixedSet S X_hist t₀).Nonempty) : ∃ X,
      X ∈ coupledPrefixFixedSet S X_hist t₀ ∧
      IsMinOn (horizonCostTPT S) (coupledPrefixFixedSet S X_hist t₀) X :=
  (isCompact_coupledPrefixFixedSet hS X_hist t₀).exists_isMinOn hne
    (continuous_horizonCostTPT S).continuousOn

/-- Convexity of the fixed-binary slice of `prefixFixedSet S X_hist t₀`. -/
theorem convex_prefixFixedSet_slice (S : StackingParams I N H) (X_hist : StackingVars I N H)
    (t₀ : Fin H) (x₀ : Fin N → Fin H → ℝ) (y₀ : Fin I → Fin H → ℝ) :
    Convex ℝ {X : StackingVars I N H |
      X ∈ prefixFixedSet S X_hist t₀ ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀} := by
  have heq : {X : StackingVars I N H |
      X ∈ prefixFixedSet S X_hist t₀ ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀} =
      {X : StackingVars I N H | IsVSFeasible S X ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀} ∩
      {X : StackingVars I N H | AgreesBefore t₀ X X_hist} := by
    ext X; simp [prefixFixedSet_def]; tauto
  rw [heq]; exact (convex_vsFeasible_slice S x₀ y₀).inter (convex_agreesBefore t₀ X_hist)

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (by simp [hi]))

private noncomputable def stackingLin (f : StackingVars I N H → ℝ)
    (hadd : ∀ X Y, f (X + Y) = f X + f Y) (hsmul : ∀ c X, f (c • X) = c * f X) :
    StackingVars I N H →ₗ[ℝ] ℝ where toFun := f; map_add' := hadd; map_smul' := hsmul

private lemma convexOn_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ L :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [map_add, map_smul, smul_eq_mul]⟩

/-- Global convexity of the per-slot TOU cost `slotCostTOU S · t` under physical parameters. -/
theorem convexOn_slotCostTOU {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (t : Fin H) : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ slotCostTOU S X t := by
  let lEV : StackingVars I N H →ₗ[ℝ] (Fin N → ℝ) × (Fin N → ℝ) :=
    { toFun := fun X ↦ (fun u ↦ X.comm.pEVc u t, fun u ↦ X.comm.pEVd u t),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let lTemp : StackingVars I N H →ₗ[ℝ] (Fin I → ℝ) :=
    { toFun := fun X i ↦ X.comm.tInB i t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hgrid : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ gridCostAtTOU S.comm X.comm t := by
    simp only [gridCostAtTOU_apply]; exact convexOn_finset_sum Finset.univ fun i _ ↦
      convexOn_linearMap (stackingLin (fun X ↦ S.comm.touPrice t * X.comm.pGrid i t * S.comm.dt)
        (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring))
  have hbat : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
      batteryDegradationCostAt S.comm X.comm t := by
    simp only [batteryDegradationCostAt_apply]; exact (convexOn_batteryDegradationCostAt S.comm
      hS.comm_physical.alphaB_nonneg).comp_linearMap lEV
  have hdisc : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦
      discomfortCostAt S.comm X.comm t := by
    simp only [discomfortCostAt_apply]; exact (convexOn_discomfortCostAt S.comm
      hS.comm_physical.betaAC_nonneg).comp_linearMap lTemp
  have hv2g : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ -v2gRevenueAt S X t := by
    have heq : (fun X : StackingVars I N H ↦ -v2gRevenueAt S X t) =
        fun X ↦ ∑ i : Fin I, (-S.v2gPrice t * S.comm.dt) * X.pV2G i t := by
      ext X; simp only [v2gRevenueAt_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]; exact convexOn_finset_sum Finset.univ fun i _ ↦ convexOn_linearMap (stackingLin
      (fun X ↦ (-S.v2gPrice t * S.comm.dt) * X.pV2G i t) (fun _ _ ↦ by simp; ring)
      (fun _ _ ↦ by simp; ring))
  have heq : (fun X : StackingVars I N H ↦ slotCostTOU S X t) = fun X ↦ ((gridCostAtTOU S.comm
      X.comm t + batteryDegradationCostAt S.comm X.comm t) + discomfortCostAt S.comm X.comm t) +
      (-v2gRevenueAt S X t) := by ext X; simp only [slotCostTOU_apply]; ring
  rw [heq]; exact ((hgrid.add hbat).add hdisc).add hv2g

/-- Global convexity of `shrinkingCostTOU S · t₀` under physical parameters. -/
theorem convexOn_shrinkingCostTOU {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (t₀ : Fin H) : ConvexOn ℝ Set.univ fun X : StackingVars I N H ↦ shrinkingCostTOU S X t₀ := by
  have heq : (fun X : StackingVars I N H ↦ shrinkingCostTOU S X t₀) =
      fun X ↦ ∑ t ∈ shrinkingWindow H t₀, slotCostTOU S X t :=
    funext (shrinkingCostTOU_apply S · t₀)
  rw [heq]; exact convexOn_finset_sum (shrinkingWindow H t₀) fun t _ ↦ convexOn_slotCostTOU hS t

/-- Convexity of the shrinking-window TOU objective on any fixed-binary slice of
`prefixFixedSet S X_hist t₀`. -/
theorem convexOn_shrinkingCostTOU_slice {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (X_hist : StackingVars I N H) (t₀ : Fin H)
    (x₀ : Fin N → Fin H → ℝ) (y₀ : Fin I → Fin H → ℝ) :
    ConvexOn ℝ {X : StackingVars I N H |
      X ∈ prefixFixedSet S X_hist t₀ ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀}
      (fun X ↦ shrinkingCostTOU S X t₀) :=
  (convexOn_shrinkingCostTOU hS t₀).subset (Set.subset_univ _)
    (convex_prefixFixedSet_slice S X_hist t₀ x₀ y₀)

/-- Convexity of the TPT objective on any fixed-binary slice of `prefixFixedSet S X_hist t₀`. -/
theorem convexOn_horizonCostTPT_prefixSlice [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (X_hist : StackingVars I N H) (t₀ : Fin H)
    (x₀ : Fin N → Fin H → ℝ) (y₀ : Fin I → Fin H → ℝ) :
    ConvexOn ℝ {X : StackingVars I N H |
      X ∈ prefixFixedSet S X_hist t₀ ∧ X.comm.xBin = x₀ ∧ X.yBin = y₀} (horizonCostTPT S) :=
  (convexOn_horizonCostTPT hS).subset (Set.subset_univ _)
    (convex_prefixFixedSet_slice S X_hist t₀ x₀ y₀)

end SubproblemS1

/-! ### Dynamic rolling-horizon execution (`Algorithm 1`, `\label{Process}`) and optimality -/

section RollingHorizonExecution

variable {I N H : ℕ}

/-- Dynamic rolling-horizon execution predicate (`Algorithm 1`, `\label{Process}`, TOU objective):
at every slot `t₀`, `S_pred t₀` matches realized data `S_true` up to `t₀`, the rolling plan
`X_plan t₀` solves the shrinking-window TOU subproblem on `prefixFixedSet (S_pred t₀) X_exec t₀`,
and the executed trajectory `X_exec` implements the current-slot decision `X_plan t₀` at `t₀`. -/
def IsRHOExecutionTOU (S_true : StackingParams I N H) (S_pred : Fin H → StackingParams I N H)
    (X_plan : Fin H → StackingVars I N H) (X_exec : StackingVars I N H) : Prop :=
  (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
    prefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (fun Y ↦ shrinkingCostTOU (S_pred t₀) Y t₀)
    (prefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧ ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)
lemma isRHOExecutionTOU_def (S_true : StackingParams I N H) (S_pred : Fin H → StackingParams I N H)
    (X_plan : Fin H → StackingVars I N H) (X_exec : StackingVars I N H) :
    IsRHOExecutionTOU S_true S_pred X_plan X_exec = ((∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true)
      ∧ (∀ t₀, X_plan t₀ ∈ prefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (fun Y ↦
        shrinkingCostTOU (S_pred t₀) Y t₀) (prefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)) := rfl
@[simp, grind =]
lemma isRHOExecutionTOU_iff (S_true : StackingParams I N H) (S_pred : Fin H → StackingParams I N H)
    (X_plan : Fin H → StackingVars I N H) (X_exec : StackingVars I N H) :
    IsRHOExecutionTOU S_true S_pred X_plan X_exec ↔ (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true)
      ∧ (∀ t₀, X_plan t₀ ∈ prefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (fun Y ↦
        shrinkingCostTOU (S_pred t₀) Y t₀) (prefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀) := Iff.rfl

/-- Dynamic rolling-horizon execution predicate (`Algorithm 1`, TPT objective). -/
def IsRHOExecutionTPT [Nonempty (Fin H)] (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : Prop :=
  (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
    prefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (horizonCostTPT (S_pred t₀))
    (prefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧ ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)
lemma isRHOExecutionTPT_def [Nonempty (Fin H)] (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : IsRHOExecutionTPT S_true S_pred X_plan X_exec =
      ((∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
        prefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (horizonCostTPT (S_pred t₀))
        (prefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)) := rfl
@[simp, grind =]
lemma isRHOExecutionTPT_iff [Nonempty (Fin H)] (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : IsRHOExecutionTPT S_true S_pred X_plan X_exec ↔
      (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
        prefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (horizonCostTPT (S_pred t₀))
        (prefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀) := Iff.rfl

/-- V2B-priority-coupled dynamic rolling-horizon execution predicate (TOU objective). -/
def IsRHOExecutionCoupledTOU (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : Prop :=
  (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
    coupledPrefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (fun Y ↦ shrinkingCostTOU
    (S_pred t₀) Y t₀) (coupledPrefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
  ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)
lemma isRHOExecutionCoupledTOU_def (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : IsRHOExecutionCoupledTOU S_true S_pred X_plan X_exec =
      ((∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
        coupledPrefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (fun Y ↦ shrinkingCostTOU
        (S_pred t₀) Y t₀) (coupledPrefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)) := rfl
@[simp, grind =]
lemma isRHOExecutionCoupledTOU_iff (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : IsRHOExecutionCoupledTOU S_true S_pred X_plan X_exec ↔
      (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
        coupledPrefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (fun Y ↦ shrinkingCostTOU
        (S_pred t₀) Y t₀) (coupledPrefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀) := Iff.rfl

/-- V2B-priority-coupled dynamic rolling-horizon execution predicate (TPT objective). -/
def IsRHOExecutionCoupledTPT [Nonempty (Fin H)] (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : Prop :=
  (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
    coupledPrefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (horizonCostTPT (S_pred t₀))
    (coupledPrefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
  ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)
lemma isRHOExecutionCoupledTPT_def [Nonempty (Fin H)] (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : IsRHOExecutionCoupledTPT S_true S_pred X_plan X_exec =
      ((∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
        coupledPrefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (horizonCostTPT (S_pred t₀))
        (coupledPrefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀)) := rfl
@[simp, grind =]
lemma isRHOExecutionCoupledTPT_iff [Nonempty (Fin H)] (S_true : StackingParams I N H)
    (S_pred : Fin H → StackingParams I N H) (X_plan : Fin H → StackingVars I N H)
    (X_exec : StackingVars I N H) : IsRHOExecutionCoupledTPT S_true S_pred X_plan X_exec ↔
      (∀ t₀, AgreesParamsUpTo t₀ (S_pred t₀) S_true) ∧ (∀ t₀, X_plan t₀ ∈
        coupledPrefixFixedSet (S_pred t₀) X_exec t₀ ∧ IsMinOn (horizonCostTPT (S_pred t₀))
        (coupledPrefixFixedSet (S_pred t₀) X_exec t₀) (X_plan t₀)) ∧
      ∀ t₀, AgreesAt t₀ X_exec (X_plan t₀) := Iff.rfl

private lemma isCommunityFeasible_of_rhoData {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hpar : ∀ t₀ : Fin H, AgreesParamsUpTo t₀ (S_pred t₀) S_true)
    (hplan : ∀ t₀ : Fin H, X_plan t₀ ∈ prefixFixedSet (S_pred t₀) X_exec t₀)
    (hat : ∀ t₀ : Fin H, AgreesAt t₀ X_exec (X_plan t₀)) :
    IsCommunityFeasible S_true.comm X_exec.comm := by
  have hp (t : Fin H) := (agreesParamsUpTo_iff t (S_pred t) S_true).mp (hpar t)
  have hs (t : Fin H) := (agreesStaticParams_iff (S_pred t) S_true).mp (hp t).1
  rw [isCommunityFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u t hpark; rcases hs t with ⟨hdt, _, _, _, _, _, hce, hde, _⟩
    obtain ⟨harr_iff, harr_imp⟩ := (hp t).2.2 u
    obtain ⟨harr_eq, hdep_eq, hinit_eq, _⟩ :=
      harr_imp (harr_iff.mpr ((isParked_iff S_true.comm u t).mp hpark).1)
    have hpark_pred : IsParked (S_pred t).comm u t := by
      rw [isParked_iff] at hpark ⊢; exact ⟨harr_eq ▸ hpark.1, hdep_eq ▸ hpark.2⟩
    have hprev : evSocPrev S_true.comm X_exec.comm u t =
        evSocPrev (S_pred t).comm (X_plan t).comm u t := by
      simp only [evSocPrev_apply]
      by_cases hcond : t = S_true.comm.arrivalSlot u ∨ t.val = 0
      · have hcond' : t = (S_pred t).comm.arrivalSlot u ∨ t.val = 0 :=
          hcond.elim (fun h ↦ Or.inl (h.trans harr_eq.symm)) Or.inr
        simp only [dite_eq_left hcond, dite_eq_left hcond']; exact hinit_eq.symm
      · have hcond' : ¬(t = (S_pred t).comm.arrivalSlot u ∨ t.val = 0) :=
          fun h ↦ h.elim (fun heq ↦ hcond (Or.inl (heq.trans harr_eq)))
            (fun ht0 ↦ hcond (Or.inr ht0))
        simp only [dite_eq_right hcond, dite_eq_right hcond']
        exact ((hplan t).2.agreesAt_of_lt (Fin.lt_def.mpr (Nat.sub_lt
          (Nat.pos_of_ne_zero (not_or.mp hcond).2) Nat.zero_lt_one))).bEV u |>.symm
    rw [(hat t).bEV u, (hplan t).1.community.ev_soc_step hpark_pred, hprev, ← congrFun hce u,
      ← congrFun hde u, hdt, (hat t).pEVc u, (hat t).pEVd u]
  · intro u; let t := S_true.comm.departureSlot u; obtain ⟨hiff, himp⟩ := (hp t).2.2 u
    obtain ⟨_, hdep_eq, _, hdes_eq⟩ := himp (hiff.mpr (hS.comm_physical.arrival_le_departure u))
    have hdep := (hplan t).1.community.ev_soc_departure u
    have hteq : t = (S_pred t).comm.departureSlot u := hdep_eq.symm
    rw [(hat t).bEV u]; rw [← hteq] at hdep; rw [hdep, hdes_eq]
  · intro u t; rcases hs t with ⟨_, _, hminS, hmaxS, _⟩
    rw [← congrFun hminS u, ← congrFun hmaxS u, (hat t).bEV u]
    exact (hplan t).1.community.ev_soc_bounds u t
  · intro u t; rcases hs t with ⟨_, _, _, _, hmaxC, _⟩
    rw [← congrFun hmaxC u, (hat t).pEVc u, (hat t).xBin u]
    exact (hplan t).1.community.ev_charge_bounds u t
  · intro u t; rcases hs t with ⟨_, _, _, _, _, hmaxD, _⟩
    rw [← congrFun hmaxD u, (hat t).pEVd u, (hat t).xBin u]
    exact (hplan t).1.community.ev_discharge_bounds u t
  · intro u t; rw [(hat t).xBin u]; exact (hplan t).1.community.xBin_isBinary u t
  · intro u t hnp; obtain ⟨_, himp⟩ := (hp t).2.2 u
    have hnp_pred : ¬IsParked (S_pred t).comm u t := fun hpk ↦ by
      rw [isParked_iff] at hpk; obtain ⟨ha, hd, _⟩ := himp hpk.1
      exact hnp ((isParked_iff S_true.comm u t).mpr ⟨ha ▸ hpk.1, hd ▸ hpk.2⟩)
    obtain ⟨hc, hd⟩ := (hplan t).1.community.unparked_zero hnp_pred
    exact ⟨(hat t).pEVc u |>.trans hc, (hat t).pEVd u |>.trans hd⟩
  · intro i t
    have hevset : evSet S_true.comm i = evSet (S_pred t).comm i := by
      ext u; simp only [mem_evSet_iff, (hs t).2.1]
    rw [hevset, (hat t).pEVEx i, (hplan t).1.community.ev_export_eq i t]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [(hat t).pEVd u, (hat t).pEVc u]
  · intro i t; rcases hs t with ⟨hdt, _, _, _, _, _, _, _, _, hinT, _, hcap, hres, hmod, _⟩
    have hprev : tempPrev S_true.comm X_exec.comm i t =
        tempPrev (S_pred t).comm (X_plan t).comm i t := by
      simp only [tempPrev_apply]
      by_cases ht0 : t.val = 0
      · simp only [dite_eq_left ht0]; exact (congrFun hinT i).symm
      · simp only [dite_eq_right ht0]; exact ((hplan t).2.agreesAt_of_lt (Fin.lt_def.mpr
          (Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.zero_lt_one))).tInB i |>.symm
    rw [(hat t).tInB i, (hplan t).1.community.hvac_step i t, hvacRcStep_apply, hvacRcStep_apply,
      hprev, (hat t).pAC i, congrFun hcap i, congrFun hres i, congrFun hmod i, hdt,
      ((hp t).2.1 t le_rfl |>.1 i).2.2.1]
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hminAC, hmaxAC, _⟩
    rw [← congrFun hminAC i, ← congrFun hmaxAC i, (hat t).pAC i]
    exact (hplan t).1.community.ac_bounds i t
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hminT, hmaxT, _⟩
    rw [← congrFun hminT i, ← congrFun hmaxT i, (hat t).tInB i]
    exact (hplan t).1.community.temp_bounds i t
  · intro i t; rw [← ((hp t).2.1 t le_rfl |>.1 i).2.1, (hat t).pRenew i]
    exact (hplan t).1.community.renew_bounds i t
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmaxG, _⟩
    rw [← congrFun hmaxG i, (hat t).pGrid i]; exact (hplan t).1.community.grid_bounds i t
  · intro i t; rw [← ((hp t).2.1 t le_rfl |>.1 i).1, (hat t).pAC i, (hat t).pRenew i]
    exact (hplan t).1.community.pv_balance i t
  · intro i t; rw [(hat t).pRcEx i, (hat t).pEVEx i, (hat t).pAC i, (hat t).pRenew i,
      ← ((hp t).2.1 t le_rfl |>.1 i).1]; exact (hplan t).1.community.rc_export_eq i t

private lemma isVSFeasible_of_rhoData {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hpar : ∀ t₀ : Fin H, AgreesParamsUpTo t₀ (S_pred t₀) S_true)
    (hplan : ∀ t₀ : Fin H, X_plan t₀ ∈ prefixFixedSet (S_pred t₀) X_exec t₀)
    (hat : ∀ t₀ : Fin H, AgreesAt t₀ X_exec (X_plan t₀)) : IsVSFeasible S_true X_exec := by
  have hp (t : Fin H) := (agreesParamsUpTo_iff t (S_pred t) S_true).mp (hpar t)
  have hs (t : Fin H) := (agreesStaticParams_iff (S_pred t) S_true).mp (hp t).1
  rw [isVSFeasible_iff]
  refine ⟨isCommunityFeasible_of_rhoData hS hpar hplan hat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDistFlowFeeder_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t; rw [(hat t).pFlow i.succ, (hat t).pFlow i.castSucc, (hat t).pRcEx i]
      exact (hplan t).1.feeder.pFlow_succ i t
    · intro k t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, hminP, hmaxP, _⟩
      rw [← congrFun hminP k, ← congrFun hmaxP k, (hat t).pFlow k]
      exact (hplan t).1.feeder.pFlow_bounds k t
    · intro i t; rw [(hat t).qFlow i.succ, (hat t).qFlow i.castSucc,
        ← ((hp t).2.1 t le_rfl |>.1 i).2.2.2]; exact (hplan t).1.feeder.qFlow_succ i t
    · intro k t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, hminQ, hmaxQ, _⟩
      rw [← congrFun hminQ k, ← congrFun hmaxQ k, (hat t).qFlow k]
      exact (hplan t).1.feeder.qFlow_bounds k t
    · intro i t; rcases hs t with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbr, hbx, _⟩
      rw [(hat t).voltage i.succ, (hat t).voltage i.castSucc, (hat t).pFlow i.succ,
        (hat t).qFlow i.succ, ← congrFun hbr i, ← congrFun hbx i, ← ((hp t).2.1 t le_rfl).2.2.2.2]
      exact (hplan t).1.feeder.voltage_succ i t
    · intro k t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, hminV, hmaxV, _⟩
      rw [← congrFun hminV k, ← congrFun hmaxV k, (hat t).voltage k]
      exact (hplan t).1.feeder.voltage_bounds k t
  · rw [isSubstationAnchored_iff]; intro t
    rw [(hat t).voltage 0, ← ((hp t).2.1 t le_rfl).2.2.2.2]; exact (hplan t).1.substationAnchored t
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hv2b, _⟩
    rw [← congrFun hv2b i, (hat t).pV2B i]; exact (hplan t).1.v2b_bounds i t
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, hv2g, _⟩
    rw [← congrFun hv2g i, (hat t).pV2G i]; exact (hplan t).1.v2g_bounds i t
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hets, _⟩
    rw [← congrFun hets i, (hat t).pETs i]; exact (hplan t).1.ets_bounds i t
  · intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hetb, _⟩
    rw [← congrFun hetb i, (hat t).pETb i]; exact (hplan t).1.etb_bounds i t
  · intro t; rw [etMarketBalance_iff]
    calc ∑ i : Fin I, X_exec.pETs i t = ∑ i : Fin I, (X_plan t).pETs i t :=
          Finset.sum_congr rfl fun i _ ↦ (hat t).pETs i
      _ = ∑ i : Fin I, (X_plan t).pETb i t :=
          (etMarketBalance_iff _ t).mp ((hplan t).1.et_balance t)
      _ = ∑ i : Fin I, X_exec.pETb i t := Finset.sum_congr rfl fun i _ ↦ ((hat t).pETb i).symm
  · rw [isBigMV2XBalance_iff]
    intro i t; rcases hs t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hM⟩
    have hbig := (isBigMV2XBalance_iff (S_pred t) (X_plan t)).mp (hplan t).1.bigM_balance i t
    rw [← hM, (hat t).yBin i, (hat t).pV2G i, (hat t).pETs i, (hat t).pRcEx i, (hat t).pGrid i,
      (hat t).pETb i]; exact hbig

private lemma isV2BPriorityCoupled_of_rhoData {S_true : StackingParams I N H}
    {S_pred : Fin H → StackingParams I N H} {X_plan : Fin H → StackingVars I N H}
    {X_exec : StackingVars I N H} (hpar : ∀ t₀ : Fin H, AgreesParamsUpTo t₀ (S_pred t₀) S_true)
    (hcoup : ∀ t₀ : Fin H, IsV2BPriorityCoupled (S_pred t₀) (X_plan t₀))
    (hat : ∀ t₀ : Fin H, AgreesAt t₀ X_exec (X_plan t₀)) : IsV2BPriorityCoupled S_true X_exec := by
  rw [isV2BPriorityCoupled_iff]; intro i t
  have hp := (agreesParamsUpTo_iff t (S_pred t) S_true).mp (hpar t)
  rcases (agreesStaticParams_iff (S_pred t) S_true).mp hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv2b, _⟩
  have heq := (isV2BPriorityCoupled_iff (S_pred t) (X_plan t)).mp (hcoup t) i t
  rw [(hat t).pV2B i, heq, v2bPriorityTarget_apply, v2bPriorityTarget_apply, (hat t).pEVEx i,
    (hat t).pAC i, (hat t).pRenew i, ← congrFun hv2b i, ← (hp.2.1 t le_rfl |>.1 i).1]

/-- Realized feasibility theorem for TOU rolling-horizon execution. -/
theorem isVSFeasible_of_isRHOExecutionTOU {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hExec : IsRHOExecutionTOU S_true S_pred X_plan X_exec) : IsVSFeasible S_true X_exec :=
  isVSFeasible_of_rhoData hS hExec.1 (fun t₀ ↦ (hExec.2.1 t₀).1) hExec.2.2

/-- Realized feasibility theorem for TPT rolling-horizon execution. -/
theorem isVSFeasible_of_isRHOExecutionTPT [Nonempty (Fin H)] {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hExec : IsRHOExecutionTPT S_true S_pred X_plan X_exec) : IsVSFeasible S_true X_exec :=
  isVSFeasible_of_rhoData hS hExec.1 (fun t₀ ↦ (hExec.2.1 t₀).1) hExec.2.2

/-- Realized coupled feasibility theorem for coupled TOU rolling-horizon execution. -/
theorem isVSCoupledFeasible_of_isRHOExecutionCoupledTOU {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hExec : IsRHOExecutionCoupledTOU S_true S_pred X_plan X_exec) :
    IsVSCoupledFeasible S_true X_exec :=
  ⟨isVSFeasible_of_rhoData hS hExec.1 (fun t₀ ↦ ⟨(hExec.2.1 t₀).1.1.1, (hExec.2.1 t₀).1.2⟩)
      hExec.2.2,
    isV2BPriorityCoupled_of_rhoData hExec.1 (fun t₀ ↦ (hExec.2.1 t₀).1.1.2) hExec.2.2⟩

/-- Realized coupled feasibility theorem for coupled TPT rolling-horizon execution. -/
theorem isVSCoupledFeasible_of_isRHOExecutionCoupledTPT [Nonempty (Fin H)]
    {S_true : StackingParams I N H} (hS : IsPhysicalStackingParams S_true)
    {S_pred : Fin H → StackingParams I N H} {X_plan : Fin H → StackingVars I N H}
    {X_exec : StackingVars I N H} (hExec : IsRHOExecutionCoupledTPT S_true S_pred X_plan X_exec) :
    IsVSCoupledFeasible S_true X_exec :=
  ⟨isVSFeasible_of_rhoData hS hExec.1 (fun t₀ ↦ ⟨(hExec.2.1 t₀).1.1.1, (hExec.2.1 t₀).1.2⟩)
      hExec.2.2,
    isV2BPriorityCoupled_of_rhoData hExec.1 (fun t₀ ↦ (hExec.2.1 t₀).1.1.2) hExec.2.2⟩

/-- Offline perfect-prediction TOU lower bound on any `IsVSFeasible` trajectory. -/
theorem offline_le_rho_cost_TOU {S_true : StackingParams I N H} {X_opt X_exec : StackingVars I N H}
    (hOpt : IsMinOn (horizonCostTOU S_true) {X | IsVSFeasible S_true X} X_opt)
    (hExec : IsVSFeasible S_true X_exec) :
    horizonCostTOU S_true X_opt ≤ horizonCostTOU S_true X_exec := hOpt hExec
/-- Offline perfect-prediction TPT lower bound on any `IsVSFeasible` trajectory. -/
theorem offline_le_rho_cost_TPT [Nonempty (Fin H)] {S_true : StackingParams I N H}
    {X_opt X_exec : StackingVars I N H}
    (hOpt : IsMinOn (horizonCostTPT S_true) {X | IsVSFeasible S_true X} X_opt)
    (hExec : IsVSFeasible S_true X_exec) :
    horizonCostTPT S_true X_opt ≤ horizonCostTPT S_true X_exec := hOpt hExec
/-- Coupled offline perfect-prediction TOU lower bound. -/
theorem offline_le_coupled_rho_cost_TOU {S_true : StackingParams I N H}
    {X_opt X_exec : StackingVars I N H}
    (hOpt : IsMinOn (horizonCostTOU S_true) {X | IsVSCoupledFeasible S_true X} X_opt)
    (hExec : IsVSCoupledFeasible S_true X_exec) :
    horizonCostTOU S_true X_opt ≤ horizonCostTOU S_true X_exec := hOpt hExec
/-- Coupled offline perfect-prediction TPT lower bound. -/
theorem offline_le_coupled_rho_cost_TPT [Nonempty (Fin H)] {S_true : StackingParams I N H}
    {X_opt X_exec : StackingVars I N H}
    (hOpt : IsMinOn (horizonCostTPT S_true) {X | IsVSCoupledFeasible S_true X} X_opt)
    (hExec : IsVSCoupledFeasible S_true X_exec) :
    horizonCostTPT S_true X_opt ≤ horizonCostTPT S_true X_exec := hOpt hExec
/-- Offline lower bound directly from a TOU rolling-horizon execution. -/
theorem offline_le_rho_cost_TOU_of_execution {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec X_opt : StackingVars I N H}
    (hOpt : IsMinOn (horizonCostTOU S_true) {X | IsVSFeasible S_true X} X_opt)
    (hExec : IsRHOExecutionTOU S_true S_pred X_plan X_exec) :
    horizonCostTOU S_true X_opt ≤ horizonCostTOU S_true X_exec :=
  offline_le_rho_cost_TOU hOpt (isVSFeasible_of_isRHOExecutionTOU hS hExec)
/-- Offline lower bound directly from a TPT rolling-horizon execution. -/
theorem offline_le_rho_cost_TPT_of_execution [Nonempty (Fin H)] {S_true : StackingParams I N H}
    (hS : IsPhysicalStackingParams S_true) {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec X_opt : StackingVars I N H}
    (hOpt : IsMinOn (horizonCostTPT S_true) {X | IsVSFeasible S_true X} X_opt)
    (hExec : IsRHOExecutionTPT S_true S_pred X_plan X_exec) :
    horizonCostTPT S_true X_opt ≤ horizonCostTPT S_true X_exec :=
  offline_le_rho_cost_TPT hOpt (isVSFeasible_of_isRHOExecutionTPT hS hExec)

/-- Perfect-prediction exact optimality (TOU): under `S_pred t₀ = S_true`, `X_opt` yields RHO. -/
theorem isRHOExecutionTOU_of_perfectPrediction {S_true : StackingParams I N H}
    {S_pred : Fin H → StackingParams I N H} (hPred : ∀ t₀ : Fin H, S_pred t₀ = S_true)
    {X_opt : StackingVars I N H} (hFeas : IsVSFeasible S_true X_opt)
    (hOpt : IsMinOn (horizonCostTOU S_true) {X | IsVSFeasible S_true X} X_opt) :
    IsRHOExecutionTOU S_true S_pred (fun _ ↦ X_opt) X_opt := by
  rw [isRHOExecutionTOU_iff]
  refine ⟨fun t₀ ↦ hPred t₀ ▸ agreesParamsUpTo_refl t₀ S_true, fun t₀ ↦ ?_,
    fun t₀ ↦ agreesAt_refl t₀ X_opt⟩
  rw [hPred t₀]
  have hmem : X_opt ∈ prefixFixedSet S_true X_opt t₀ := ⟨hFeas, agreesBefore_refl t₀ X_opt⟩
  exact ⟨hmem, (isMinOn_horizonCostTOU_iff_shrinkingCostTOU S_true hmem).mp fun _ hY ↦ hOpt hY.1⟩
/-- Perfect-prediction exact optimality (TPT): under `S_pred t₀ = S_true`, `X_opt` yields RHO. -/
theorem isRHOExecutionTPT_of_perfectPrediction [Nonempty (Fin H)] {S_true : StackingParams I N H}
    {S_pred : Fin H → StackingParams I N H} (hPred : ∀ t₀ : Fin H, S_pred t₀ = S_true)
    {X_opt : StackingVars I N H} (hFeas : IsVSFeasible S_true X_opt)
    (hOpt : IsMinOn (horizonCostTPT S_true) {X | IsVSFeasible S_true X} X_opt) :
    IsRHOExecutionTPT S_true S_pred (fun _ ↦ X_opt) X_opt := by
  rw [isRHOExecutionTPT_iff]
  refine ⟨fun t₀ ↦ hPred t₀ ▸ agreesParamsUpTo_refl t₀ S_true, fun t₀ ↦ ?_,
    fun t₀ ↦ agreesAt_refl t₀ X_opt⟩
  rw [hPred t₀]; exact ⟨⟨hFeas, agreesBefore_refl t₀ X_opt⟩, fun _ hY ↦ hOpt hY.1⟩
/-- Coupled perfect-prediction exact optimality (TOU). -/
theorem isRHOExecutionCoupledTOU_of_perfectPrediction {S_true : StackingParams I N H}
    {S_pred : Fin H → StackingParams I N H} (hPred : ∀ t₀ : Fin H, S_pred t₀ = S_true)
    {X_opt : StackingVars I N H} (hFeas : IsVSCoupledFeasible S_true X_opt)
    (hOpt : IsMinOn (horizonCostTOU S_true) {X | IsVSCoupledFeasible S_true X} X_opt) :
    IsRHOExecutionCoupledTOU S_true S_pred (fun _ ↦ X_opt) X_opt := by
  rw [isRHOExecutionCoupledTOU_iff]
  refine ⟨fun t₀ ↦ hPred t₀ ▸ agreesParamsUpTo_refl t₀ S_true, fun t₀ ↦ ?_,
    fun t₀ ↦ agreesAt_refl t₀ X_opt⟩
  rw [hPred t₀]
  have hmem : X_opt ∈ coupledPrefixFixedSet S_true X_opt t₀ := ⟨hFeas, agreesBefore_refl _ _⟩
  exact ⟨hmem,
    (isMinOn_horizonCostTOU_iff_shrinkingCostTOU_coupled S_true hmem).mp fun _ hY ↦ hOpt hY.1⟩
/-- Coupled perfect-prediction exact optimality (TPT). -/
theorem isRHOExecutionCoupledTPT_of_perfectPrediction [Nonempty (Fin H)]
    {S_true : StackingParams I N H} {S_pred : Fin H → StackingParams I N H}
    (hPred : ∀ t₀ : Fin H, S_pred t₀ = S_true) {X_opt : StackingVars I N H}
    (hFeas : IsVSCoupledFeasible S_true X_opt)
    (hOpt : IsMinOn (horizonCostTPT S_true) {X | IsVSCoupledFeasible S_true X} X_opt) :
    IsRHOExecutionCoupledTPT S_true S_pred (fun _ ↦ X_opt) X_opt := by
  rw [isRHOExecutionCoupledTPT_iff]
  refine ⟨fun t₀ ↦ hPred t₀ ▸ agreesParamsUpTo_refl t₀ S_true, fun t₀ ↦ ?_,
    fun t₀ ↦ agreesAt_refl t₀ X_opt⟩
  rw [hPred t₀]; exact ⟨⟨hFeas, agreesBefore_refl t₀ X_opt⟩, fun _ hY ↦ hOpt hY.1⟩

private lemma exec_eq_plan_last {X_plan : Fin H → StackingVars I N H}
    {X_exec : StackingVars I N H} [NeZero H]
    (hpre : ∀ t₀ : Fin H, AgreesBefore t₀ (X_plan t₀) X_exec)
    (hat : ∀ t₀ : Fin H, AgreesAt t₀ X_exec (X_plan t₀)) :
    X_exec = X_plan ⟨H - 1, Nat.sub_lt (NeZero.pos H) Nat.one_pos⟩ :=
  ext_of_forall_agreesAt fun s ↦ (lt_or_eq_of_le (Fin.le_def.mpr (Nat.le_pred_of_lt s.isLt))).elim
    (fun hlt ↦ agreesAt_symm ((hpre ⟨H - 1, Nat.sub_lt (NeZero.pos H) Nat.one_pos⟩).agreesAt_of_lt
      hlt)) (fun heq ↦ heq ▸ hat ⟨H - 1, Nat.sub_lt (NeZero.pos H) Nat.one_pos⟩)

private lemma isMinOn_of_rho_perfect_aux [NeZero H] {S_true : StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (cost : StackingVars I N H → ℝ)
    (hstep : ∀ t₀ : Fin H, X_plan t₀ ∈ prefixFixedSet S_true X_exec t₀ ∧
      IsMinOn cost (prefixFixedSet S_true X_exec t₀) (X_plan t₀))
    (hat : ∀ t₀ : Fin H, AgreesAt t₀ X_exec (X_plan t₀)) :
    IsVSFeasible S_true X_exec ∧ IsMinOn cost {X | IsVSFeasible S_true X} X_exec := by
  have hind : ∀ k : ℕ, ∀ hk : k < H, IsMinOn cost {X | IsVSFeasible S_true X} (X_plan ⟨k, hk⟩)
      := by
    intro k; induction k with
    | zero => intro hk Y hY; exact (hstep ⟨0, hk⟩).2 ⟨hY, fun s hs ↦ absurd hs (Fin.not_lt_zero s)⟩
    | succ k ih =>
      intro hk Y hY; have hk' : k < H := Nat.lt_of_succ_lt hk
      exact ((hstep ⟨k + 1, hk⟩).2 ⟨(hstep ⟨k, hk'⟩).1.1, agreesBefore_succ_of_lt
        (hstep ⟨k, hk'⟩).1.2 (agreesAt_symm (hat ⟨k, hk'⟩)) hk⟩).trans (ih hk' hY)
  have heq := exec_eq_plan_last (fun t₀ ↦ (hstep t₀).1.2) hat
  have hlast_lt : H - 1 < H := Nat.sub_lt (NeZero.pos H) Nat.one_pos
  exact ⟨heq ▸ (hstep ⟨H - 1, hlast_lt⟩).1.1, heq ▸ hind (H - 1) hlast_lt⟩

/-- Converse optimality for TOU rolling-horizon execution under exact forecasts. -/
theorem isMinOn_of_isRHOExecutionTOU_perfectPrediction [NeZero H]
    {S_true : StackingParams I N H} {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hPred : ∀ t₀ : Fin H, S_pred t₀ = S_true)
    (hExec : IsRHOExecutionTOU S_true S_pred X_plan X_exec) : IsVSFeasible S_true X_exec ∧
      IsMinOn (horizonCostTOU S_true) {X | IsVSFeasible S_true X} X_exec := by
  refine isMinOn_of_rho_perfect_aux (horizonCostTOU S_true) (fun t₀ ↦ ?_) hExec.2.2
  have ht := hExec.2.1 t₀; rw [hPred t₀] at ht
  exact ⟨ht.1, (isMinOn_horizonCostTOU_iff_shrinkingCostTOU S_true ht.1).mpr ht.2⟩
/-- Converse optimality for TPT rolling-horizon execution under exact forecasts. -/
theorem isMinOn_of_isRHOExecutionTPT_perfectPrediction [NeZero H]
    {S_true : StackingParams I N H} {S_pred : Fin H → StackingParams I N H}
    {X_plan : Fin H → StackingVars I N H} {X_exec : StackingVars I N H}
    (hPred : ∀ t₀ : Fin H, S_pred t₀ = S_true)
    (hExec : IsRHOExecutionTPT S_true S_pred X_plan X_exec) : IsVSFeasible S_true X_exec ∧
      IsMinOn (horizonCostTPT S_true) {X | IsVSFeasible S_true X} X_exec := by
  refine isMinOn_of_rho_perfect_aux (horizonCostTPT S_true) (fun t₀ ↦ ?_) hExec.2.2
  have ht := hExec.2.1 t₀; rw [hPred t₀] at ht; exact ht

end RollingHorizonExecution

/-! ### Non-vacuity and forecast-error extra-cost witness (`I = 1, N = 1, H = 2`) -/

section ForecastErrorWitness

private noncomputable def rhoTrueParams : StackingParams 1 1 2 :=
  { comm :=
      { dt := 1, evGroup := ![0], arrivalSlot := ![0], departureSlot := ![1], initSoc := ![0],
        desSoc := ![0], minSoc := ![0], maxSoc := ![10], maxCharge := ![1], maxDischarge := ![1],
        chargeEff := ![1], dischargeEff := ![1], alphaB := 1, bdLoad := ![![0, 2]],
        outTemp := ![![20, 20]], initTemp := ![20], prefTemp := ![20], capAC := ![1], resAC := ![1],
        modeAC := ![1], minAC := ![0], maxAC := ![0], betaAC := ![1], minTemp := ![15],
        maxTemp := ![25], maxRenew := ![![0, 0]], maxGrid := ![10], touPrice := ![1, 10],
        tptEnergyPrice := 1, tptPeakPrice := 1 },
    feeder :=
      { branchR := ![1 / 100], branchX := ![1 / 100], qLoad := ![![0, 0]], vSubstation := ![1, 1],
        minP := ![-20, -20], maxP := ![20, 20], minQ := ![-10, -10], maxQ := ![10, 10],
        minV := ![9 / 10, 9 / 10], maxV := ![11 / 10, 11 / 10] },
    maxV2B := ![5], maxV2G := ![5], maxETs := ![5], maxETb := ![5],
    v2gPrice := ![1 / 2, 1 / 2], etPrice := ![1, 1], bigM := 20 }

private noncomputable def rhoParamsWithBd (bd1 : ℝ) : StackingParams 1 1 2 :=
  { rhoTrueParams with comm := { rhoTrueParams.comm with bdLoad := ![![0, bd1]] } }
private noncomputable def rhoPredParams := ![rhoParamsWithBd 0, rhoTrueParams]

private noncomputable def rhoWitnessVars (c0 d1 b0 x1 g0 g1 rc0 rc1 v2b1 : ℝ) :
    StackingVars 1 1 2 :=
  { comm :=
      { pEVc := ![![c0, 0]], pEVd := ![![0, d1]], bEV := ![![b0, 0]], xBin := ![![0, x1]],
        pEVEx := ![![-c0, d1]], pAC := 0, tInB := ![![20, 20]], pRenew := 0,
        pGrid := ![![g0, g1]], pRcEx := ![![rc0, rc1]] },
    feeder :=
      { pFlow := ![fun _ ↦ 0, ![rc0, rc1]], qFlow := 0,
        voltage := ![fun _ ↦ 1, ![1 - rc0 / 100, 1 - rc1 / 100]] },
    pV2B := ![![0, v2b1]], pV2G := 0, pETs := 0, pETb := 0, yBin := ![![1, 1]] }

private noncomputable def rhoOptVars := rhoWitnessVars 1 1 1 1 1 1 (-1) (-1) 1
private noncomputable def rhoPlanZeroVars := rhoWitnessVars 0 0 0 0 0 0 0 0 0
private noncomputable def rhoExecErrVars := rhoWitnessVars 0 0 0 0 0 2 0 (-2) 0

private lemma isPhysical_rhoTrueParams : IsPhysicalStackingParams rhoTrueParams := by
  simp only [isPhysicalStackingParams_iff, isPhysicalCommunityParams_iff,
    isPhysicalFeederParams_iff, rhoTrueParams]
  refine ⟨⟨by norm_num, by norm_num, fun u ↦ by fin_cases u; norm_num, fun i ↦ by
      fin_cases i; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, fun t ↦ by fin_cases t <;> norm_num⟩,
      by norm_num, by norm_num, fun t ↦ by fin_cases t <;> norm_num⟩,
    ⟨fun i ↦ by fin_cases i; norm_num, fun k ↦ by fin_cases k <;> norm_num,
      fun t ↦ by fin_cases t <;> norm_num⟩, fun i ↦ by fin_cases i; norm_num, by norm_num⟩

private lemma rho_bigM_case {g rc : ℝ} (hg : 0 ≤ g ∧ g ≤ 10) (hbal : g + rc = 0) :
    Optimization.IsBinary (1 : ℝ) ∧ 0 ≤ -rc ∧ -rc ≤ 20 * 1 ∧ 0 ≤ g ∧ g ≤ 20 * 1 ∧
      0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 20 * (1 - 1) ∧ 0 ≤ g + rc ∧ g + rc ≤ 20 * (1 - 1) :=
  ⟨Optimization.isBinary_one, by linarith, by linarith, hg.1, by linarith, le_rfl,
    by norm_num, by linarith, by linarith⟩

private lemma isVSFeasible_rhoWitness {bd1 c0 d1 b0 x1 g0 g1 rc0 rc1 v2b1 : ℝ}
    (hbd1 : 0 ≤ bd1) (hb0 : b0 = c0) (hd1 : d1 = b0) (hc0 : 0 ≤ c0 ∧ c0 ≤ 1)
    (hd1_b : 0 ≤ d1 ∧ d1 ≤ x1) (hx1 : Optimization.IsBinary x1) (hrc0 : rc0 = -c0)
    (hrc1 : rc1 = d1 - bd1) (hg0 : 0 ≤ g0 ∧ g0 ≤ 10) (hg1 : 0 ≤ g1 ∧ g1 ≤ 10)
    (hv2b1 : 0 ≤ v2b1 ∧ v2b1 ≤ 5) (hbal0 : g0 + rc0 = 0) (hbal1 : g1 + rc1 = 0) :
    IsVSFeasible (rhoParamsWithBd bd1) (rhoWitnessVars c0 d1 b0 x1 g0 g1 rc0 rc1 v2b1) := by
  rw [isVSFeasible_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [isCommunityFeasible_iff, rhoParamsWithBd, rhoTrueParams, rhoWitnessVars]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u t _; fin_cases u; fin_cases t <;> simp [evSocPrev_apply] <;> linarith
    · intro u; fin_cases u; rfl
    · intro u t; fin_cases u; fin_cases t; { dsimp; exact ⟨by linarith, by linarith⟩ }; simp
    · intro u t; fin_cases u; fin_cases t; { simpa using hc0 }; simpa using hx1.le_one
    · intro u t; fin_cases u; fin_cases t; { simp }; simpa using hd1_b
    · intro u t; fin_cases u; fin_cases t; { simp }; simpa using hx1
    · intro u t hnp; fin_cases u; fin_cases t <;> exact absurd (by simp [isParked_iff]) hnp
    · intro i t; fin_cases i; fin_cases t <;> simp [evSet_def]
    · intro i t; fin_cases i; fin_cases t <;>
        simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply]
    · intro i t; fin_cases i; fin_cases t <;> simp
    · intro i t; fin_cases i; fin_cases t <;> norm_num
    · intro i t; fin_cases i; fin_cases t <;> simp
    · intro i t; fin_cases i; fin_cases t; { simpa using hg0 }; simpa using hg1
    · intro i t; fin_cases i; fin_cases t; { simp }; simpa using hbd1
    · intro i t; fin_cases i; fin_cases t; { simpa using hrc0 }; simpa using hrc1
  · simp only [isDistFlowFeeder_iff, rhoParamsWithBd, rhoTrueParams, rhoWitnessVars]
    refine ⟨fun i t ↦ by fin_cases i; fin_cases t <;> simp,
      fun k t ↦ by fin_cases k <;> fin_cases t <;> simp <;> constructor <;> linarith,
      fun i t ↦ by fin_cases i; fin_cases t <;> simp, fun k t ↦ by fin_cases k <;> fin_cases t <;>
      norm_num, fun i t ↦ by fin_cases i; fin_cases t <;> simp <;> ring,
      fun k t ↦ by fin_cases k <;> fin_cases t <;> simp <;> constructor <;> linarith⟩
  · intro t; fin_cases t <;> simp [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars]
  · intro i t; fin_cases i; fin_cases t; { simp [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] }
    simpa [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] using hv2b1
  · intro i t; fin_cases i; fin_cases t <;>
      dsimp [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] <;> norm_num
  · intro i t; fin_cases i; fin_cases t <;>
      dsimp [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] <;> norm_num
  · intro i t; fin_cases i; fin_cases t <;>
      dsimp [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] <;> norm_num
  · intro t; fin_cases t <;> simp [etMarketBalance_iff, rhoWitnessVars]
  · rw [isBigMV2XBalance_iff]; intro i t; fin_cases i; fin_cases t
    · simpa [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] using rho_bigM_case hg0 hbal0
    · simpa [rhoParamsWithBd, rhoTrueParams, rhoWitnessVars] using rho_bigM_case hg1 hbal1

private lemma isVSFeasible_rhoOptVars : IsVSFeasible rhoTrueParams rhoOptVars :=
  isVSFeasible_rhoWitness (by norm_num) rfl rfl (by norm_num) (by norm_num)
    Optimization.isBinary_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
private lemma isVSFeasible_rhoPlanZeroVars : IsVSFeasible (rhoPredParams 0) rhoPlanZeroVars :=
  isVSFeasible_rhoWitness le_rfl rfl rfl (by norm_num) (by norm_num) Optimization.isBinary_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
private lemma isVSFeasible_rhoExecErrVars : IsVSFeasible rhoTrueParams rhoExecErrVars :=
  isVSFeasible_rhoWitness (by norm_num) rfl rfl (by norm_num) (by norm_num)
    Optimization.isBinary_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma rho_et_zero_of_feasible {S : StackingParams 1 1 2} {Y : StackingVars 1 1 2}
    (hY : IsVSFeasible S Y) (t : Fin 2) : Y.pETs 0 t = 0 ∧ Y.pETb 0 t = 0 := by
  have hbal := (etMarketBalance_iff Y t).mp (hY.et_balance t); simp only [Fin.sum_univ_one] at hbal
  have hmul := et_buy_mul_sell_eq_zero hY.conditional_balance (hY.v2g_bounds 0 t).1
    (hY.ets_bounds 0 t).1 (hY.community.grid_bounds 0 t).1 (hY.etb_bounds 0 t).1
  rw [← hbal] at hmul; have hs0 : Y.pETs 0 t = 0 := mul_self_eq_zero.mp hmul
  exact ⟨hs0, hbal.symm.trans hs0⟩

private lemma rho_feas_structure {bd1 : ℝ} {Y : StackingVars 1 1 2}
    (hY : IsVSFeasible (rhoParamsWithBd bd1) Y) :
    Y.comm.pEVd 0 0 = 0 ∧ Y.comm.pEVc 0 1 = 0 ∧ Y.comm.pEVd 0 1 = Y.comm.pEVc 0 0 ∧
    0 ≤ Y.comm.pEVc 0 0 ∧ Y.comm.pEVc 0 0 ≤ 1 ∧ Y.comm.pRcEx 0 0 = -Y.comm.pEVc 0 0 ∧
    Y.comm.pRcEx 0 1 = Y.comm.pEVc 0 0 - bd1 ∧ Y.pV2G 0 0 = 0 ∧
    Y.comm.pGrid 0 0 = Y.comm.pEVc 0 0 ∧ Y.pETs 0 0 = 0 ∧ Y.pETb 0 0 = 0 ∧
    Y.pETs 0 1 = 0 ∧ Y.pETb 0 1 = 0 ∧ Y.comm.bEV 0 0 = Y.comm.pEVc 0 0 := by
  have hC := hY.community; have hc0_nn := (hC.ev_charge_bounds 0 0).1
  have hb0_nn : 0 ≤ Y.comm.bEV 0 0 :=
    by simpa [rhoParamsWithBd, rhoTrueParams] using (hC.ev_soc_bounds 0 0).1
  have hstep0 : Y.comm.bEV 0 0 = Y.comm.pEVc 0 0 - Y.comm.pEVd 0 0 := by
    simpa [evSocPrev_apply, rhoParamsWithBd, rhoTrueParams] using
      hC.ev_soc_step (u := 0) (t := 0) (by simp [isParked_iff, rhoParamsWithBd, rhoTrueParams])
  have hstep1 : Y.comm.bEV 0 1 = Y.comm.bEV 0 0 + Y.comm.pEVc 0 1 - Y.comm.pEVd 0 1 := by
    simpa [evSocPrev_apply, rhoParamsWithBd, rhoTrueParams] using
      hC.ev_soc_step (u := 0) (t := 1) (by simp [isParked_iff, rhoParamsWithBd, rhoTrueParams])
  have hdep : Y.comm.bEV 0 1 = 0 :=
    by simpa [rhoParamsWithBd, rhoTrueParams] using hC.ev_soc_departure 0
  have hc0_ub : Y.comm.pEVc 0 0 ≤ 1 - Y.comm.xBin 0 0 :=
    by simpa [rhoParamsWithBd, rhoTrueParams] using (hC.ev_charge_bounds 0 0).2
  have hc1_nn := (hC.ev_charge_bounds 0 1).1
  have hd0_nn := (hC.ev_discharge_bounds 0 0).1; have hd1_nn := (hC.ev_discharge_bounds 0 1).1
  have hd0_z : Y.comm.pEVd 0 0 = 0 :=
    (mul_eq_zero.mp (hC.ev_charge_mul_discharge_eq_zero 0 0)).elim (fun h ↦ by linarith) id
  have hc1_z : Y.comm.pEVc 0 1 = 0 :=
    (mul_eq_zero.mp (hC.ev_charge_mul_discharge_eq_zero 0 1)).elim id (fun h ↦ by linarith)
  have hc0_le : Y.comm.pEVc 0 0 ≤ 1 := by linarith [(hC.xBin_isBinary 0 0).nonneg]
  have hd1_eq : Y.comm.pEVd 0 1 = Y.comm.pEVc 0 0 := by linarith
  obtain ⟨hets0, hetb0⟩ := rho_et_zero_of_feasible hY 0
  obtain ⟨hets1, hetb1⟩ := rho_et_zero_of_feasible hY 1
  have hset0 : evSet (rhoParamsWithBd bd1).comm 0 = {0} := by
    ext u; fin_cases u; simp [mem_evSet_iff, rhoParamsWithBd, rhoTrueParams]
  have hevex0 : Y.comm.pEVEx 0 0 = -Y.comm.pEVc 0 0 :=
    by simpa [hset0, hd0_z] using hC.ev_export_eq 0 0
  have hevex1 : Y.comm.pEVEx 0 1 = Y.comm.pEVc 0 0 :=
    by simpa [hset0, hc1_z, hd1_eq] using hC.ev_export_eq 0 1
  have hpac0 : Y.comm.pAC 0 0 = 0 :=
    by have h := hC.ac_bounds 0 0; simp [rhoParamsWithBd, rhoTrueParams] at h; linarith
  have hpac1 : Y.comm.pAC 0 1 = 0 :=
    by have h := hC.ac_bounds 0 1; simp [rhoParamsWithBd, rhoTrueParams] at h; linarith
  have hren0 : Y.comm.pRenew 0 0 = 0 :=
    by have h := hC.renew_bounds 0 0; simp [rhoParamsWithBd, rhoTrueParams] at h; linarith
  have hren1 : Y.comm.pRenew 0 1 = 0 :=
    by have h := hC.renew_bounds 0 1; simp [rhoParamsWithBd, rhoTrueParams] at h; linarith
  have hrc0 : Y.comm.pRcEx 0 0 = -Y.comm.pEVc 0 0 :=
    by have h := hC.rc_export_eq 0 0; simp [rhoParamsWithBd, rhoTrueParams] at h; linarith
  have hrc1 : Y.comm.pRcEx 0 1 = Y.comm.pEVc 0 0 - bd1 :=
    by have h := hC.rc_export_eq 0 1; simp [rhoParamsWithBd, rhoTrueParams] at h; linarith
  have hcond0 := (hY.conditional_balance 0 0).2 (by linarith)
  have hv2g0 : Y.pV2G 0 0 = 0 := by linarith [(hY.v2g_bounds 0 0).1, hcond0.1, hets0]
  have hgrid0 : Y.comm.pGrid 0 0 = Y.comm.pEVc 0 0 := by linarith [hcond0.2, hetb0, hrc0]
  exact ⟨hd0_z, hc1_z, hd1_eq, hc0_nn, hc0_le, hrc0, hrc1, hv2g0, hgrid0,
    hets0, hetb0, hets1, hetb1, by linarith⟩

private lemma rhoOptVars_cost : horizonCostTOU rhoTrueParams rhoOptVars = 13 := by
  simp [horizonCostTOU_apply, Fin.sum_univ_two, slotCostTOU_apply, gridCostAtTOU_apply,
    batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply, rhoTrueParams,
    rhoOptVars, rhoWitnessVars]; norm_num
private lemma rhoExecErrVars_cost : horizonCostTOU rhoTrueParams rhoExecErrVars = 20 := by
  simp [horizonCostTOU_apply, Fin.sum_univ_two, slotCostTOU_apply, gridCostAtTOU_apply,
    batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply, rhoTrueParams,
    rhoExecErrVars, rhoWitnessVars]; norm_num

private lemma isMinOn_rhoOptVars :
    IsMinOn (horizonCostTOU rhoTrueParams) {X | IsVSFeasible rhoTrueParams X} rhoOptVars := by
  intro Y hY; obtain ⟨hd0, hc1, hd1, _, hc0_le, _, hrc1, hv2g0, hgrid0, _, _, hets1, hetb1, _⟩ :=
    rho_feas_structure (bd1 := 2) hY
  have hcond1 := (hY.conditional_balance 0 1).2 (by linarith)
  have hv2g1 : Y.pV2G 0 1 = 0 := by linarith [(hY.v2g_bounds 0 1).1, hcond1.1, hets1]
  have hgrid1 : Y.comm.pGrid 0 1 = 2 - Y.comm.pEVc 0 0 := by linarith [hcond1.2, hetb1, hrc1]
  have hdisc (t : Fin 2) := discomfortCostAt_nonneg isPhysical_rhoTrueParams.comm_physical Y.comm t
  have := hdisc 0; have := hdisc 1
  have hcostY : horizonCostTOU rhoTrueParams Y = (20 - 9 * Y.comm.pEVc 0 0 +
      2 * Y.comm.pEVc 0 0 ^ 2) + discomfortCostAt rhoTrueParams.comm Y.comm 0 +
      discomfortCostAt rhoTrueParams.comm Y.comm 1 := by
    simp only [horizonCostTOU_apply, Fin.sum_univ_two, slotCostTOU_apply, gridCostAtTOU_apply,
      batteryDegradationCostAt_apply, v2gRevenueAt_apply, Fin.sum_univ_one]
    rw [hgrid0, hgrid1, hd0, hc1, hd1, hv2g0, hv2g1]; simp [rhoTrueParams]; ring
  change horizonCostTOU rhoTrueParams rhoOptVars ≤ horizonCostTOU rhoTrueParams Y
  rw [rhoOptVars_cost, hcostY]
  linarith [mul_nonneg (sub_nonneg.mpr hc0_le) (show (0 : ℝ) ≤ 7 - 2 * Y.comm.pEVc 0 0 by linarith)]

private lemma isRHOExecution_err_witness :
    IsRHOExecutionTOU rhoTrueParams rhoPredParams ![rhoPlanZeroVars, rhoExecErrVars]
      rhoExecErrVars := by
  rw [isRHOExecutionTOU_iff]; refine ⟨?_, ?_, ?_⟩
  · intro t₀; fin_cases t₀
    · simp only [agreesParamsUpTo_iff, agreesStaticParams_iff, rhoPredParams, rhoParamsWithBd,
        rhoTrueParams]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩, fun s hs ↦ ?_, fun _ ↦ ⟨Iff.rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩⟩
      have hs0 : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hs)); subst hs0
      exact ⟨fun i ↦ by fin_cases i; exact ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · simp only [rhoPredParams]; exact agreesParamsUpTo_refl 1 rhoTrueParams
  · intro t₀; fin_cases t₀
    · refine ⟨⟨isVSFeasible_rhoPlanZeroVars, agreesBefore_zero _ _⟩, fun Y hY ↦ ?_⟩
      change shrinkingCostTOU (rhoPredParams 0) rhoPlanZeroVars 0 ≤
        shrinkingCostTOU (rhoPredParams 0) Y 0
      have hfeas : IsVSFeasible (rhoParamsWithBd 0) Y := by simpa [rhoPredParams] using hY.1
      obtain ⟨hd0, hc1, hd1, hc0_nn, _, _, _, hv2g0, hgrid0, _, _, hets1, _, _⟩ :=
        rho_feas_structure (bd1 := 0) hfeas
      have hv2g1 : Y.pV2G 0 1 = Y.comm.pEVc 0 0 := by
        by_cases hpos : 0 < Y.comm.pEVc 0 0
        · have h1 := (hfeas.conditional_balance 0 1).1 (by linarith); linarith [h1.1, hets1]
        · have hcz : Y.comm.pEVc 0 0 = 0 := le_antisymm (not_lt.mp hpos) hc0_nn
          have h1 := (hfeas.conditional_balance 0 1).2 (by linarith)
          linarith [(hfeas.v2g_bounds 0 1).1, h1.1, hets1]
      have hzero : shrinkingCostTOU (rhoPredParams 0) rhoPlanZeroVars 0 = 0 := by
        simp [shrinkingCostTOU_apply, shrinkingWindow_zero, slotCostTOU_apply, gridCostAtTOU_apply,
          batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply,
          rhoPredParams, rhoParamsWithBd, rhoTrueParams, rhoPlanZeroVars, rhoWitnessVars]
      rw [hzero, shrinkingCostTOU_apply, shrinkingWindow_zero, Fin.sum_univ_two]
      have hg1_nn := (hfeas.community.grid_bounds 0 1).1
      have hdisc (t : Fin 2) := discomfortCostAt_nonneg (by simpa [rhoPredParams, rhoParamsWithBd]
        using isPhysical_rhoTrueParams.comm_physical) Y.comm t
      have := hdisc 0; have := hdisc 1
      simp only [slotCostTOU_apply, gridCostAtTOU_apply, batteryDegradationCostAt_apply,
        v2gRevenueAt_apply, Fin.sum_univ_one]
      rw [hgrid0, hd0, hc1, hd1, hv2g0, hv2g1]; simp [rhoPredParams, rhoParamsWithBd, rhoTrueParams]
      nlinarith [sq_nonneg (Y.comm.pEVc 0 0)]
    · refine ⟨⟨isVSFeasible_rhoExecErrVars, agreesBefore_refl 1 rhoExecErrVars⟩, fun Y hY ↦ ?_⟩
      change shrinkingCostTOU rhoTrueParams rhoExecErrVars 1 ≤ shrinkingCostTOU rhoTrueParams Y 1
      have hfeas : IsVSFeasible rhoTrueParams Y := by simpa [rhoPredParams] using hY.1
      have hb0_z : Y.comm.bEV 0 0 = 0 := by simpa [rhoExecErrVars, rhoWitnessVars] using
        (hY.2.agreesAt_of_lt (s := 0) (by decide)).bEV 0
      obtain ⟨_, hc1_z, hd1_eq, _, _, _, hrc1, _, _, _, _, hets1, hetb1, hb0_eq⟩ :=
        rho_feas_structure (bd1 := 2) hfeas
      have hc0_z : Y.comm.pEVc 0 0 = 0 := hb0_eq.symm.trans hb0_z
      have hd1_z : Y.comm.pEVd 0 1 = 0 := hd1_eq.trans hc0_z
      have hcond1 := (hfeas.conditional_balance 0 1).2 (by linarith)
      have hv2g1 : Y.pV2G 0 1 = 0 := by linarith [(hfeas.v2g_bounds 0 1).1, hcond1.1, hets1]
      have hgrid1 : Y.comm.pGrid 0 1 = 2 := by linarith [hcond1.2, hetb1, hrc1]
      have hwin1 : shrinkingWindow 2 1 = {1} := shrinkingWindow_last 1
      have hcost_exec : shrinkingCostTOU rhoTrueParams rhoExecErrVars 1 = 20 := by
        simp [shrinkingCostTOU_apply, hwin1, slotCostTOU_apply, gridCostAtTOU_apply,
          batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply,
          rhoTrueParams, rhoExecErrVars, rhoWitnessVars]; norm_num
      rw [hcost_exec, shrinkingCostTOU_apply, hwin1, Finset.sum_singleton]
      simp only [slotCostTOU_apply, gridCostAtTOU_apply, batteryDegradationCostAt_apply,
        v2gRevenueAt_apply, Fin.sum_univ_one]
      rw [hgrid1, hc1_z, hd1_z, hv2g1]; simp [rhoTrueParams]
      linarith [sq_nonneg (Y.comm.tInB 0 1 - 20)]
  · intro t₀; fin_cases t₀
    · simp only [agreesAt_iff, rhoExecErrVars, rhoPlanZeroVars, rhoWitnessVars]
      exact ⟨fun u ↦ by fin_cases u; simp, fun i ↦ by fin_cases i; simp,
        fun k ↦ by fin_cases k <;> simp, fun i ↦ by fin_cases i; simp⟩
    · exact agreesAt_refl 1 rhoExecErrVars
/-- Non-vacuity and forecast-error extra-cost witness (`I = 1`, `N = 1`, `H = 2`). -/
theorem exists_rho_perfect_and_forecast_error_witness :
    ∃ (S_true : StackingParams 1 1 2) (S_pred : Fin 2 → StackingParams 1 1 2)
      (X_opt : StackingVars 1 1 2) (X_plan_err : Fin 2 → StackingVars 1 1 2)
      (X_exec_err : StackingVars 1 1 2), IsPhysicalStackingParams S_true ∧
      IsVSFeasible S_true X_opt ∧ IsMinOn (horizonCostTOU S_true) {X | IsVSFeasible S_true X} X_opt
      ∧ IsRHOExecutionTOU S_true (fun _ ↦ S_true) (fun _ ↦ X_opt) X_opt ∧
      (S_pred 0).comm.bdLoad 0 1 ≠ S_true.comm.bdLoad 0 1 ∧
      IsRHOExecutionTOU S_true S_pred X_plan_err X_exec_err ∧ IsVSFeasible S_true X_exec_err ∧
      horizonCostTOU S_true X_opt < horizonCostTOU S_true X_exec_err := by
  refine ⟨rhoTrueParams, rhoPredParams, rhoOptVars, ![rhoPlanZeroVars, rhoExecErrVars],
    rhoExecErrVars, isPhysical_rhoTrueParams, isVSFeasible_rhoOptVars, isMinOn_rhoOptVars,
    isRHOExecutionTOU_of_perfectPrediction (fun _ ↦ rfl) isVSFeasible_rhoOptVars isMinOn_rhoOptVars,
    ?_, isRHOExecution_err_witness,
    isVSFeasible_of_isRHOExecutionTOU isPhysical_rhoTrueParams isRHOExecution_err_witness, ?_⟩
  · simp [rhoPredParams, rhoParamsWithBd, rhoTrueParams]
  · rw [rhoOptVars_cost, rhoExecErrVars_cost]; norm_num

end ForecastErrorWitness

end Papers.arxiv_2502_09290
