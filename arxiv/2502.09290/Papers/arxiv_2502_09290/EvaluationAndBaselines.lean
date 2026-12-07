module
/- Source paper attribution (adapted work):
   Adapted from Canchen Jiang, Ariel Liebman, Bo Jie, Hao Wang
   (https://arxiv.org/abs/2502.09290); copyright (c) 2025 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/
public import Papers.arxiv_2502_09290.ValueStacking
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Optimization.Control.DirectTranscription
/-!
# Evaluation Metrics, Baseline Optimization Problems, and V2B Priority Dominance
Lean 4 formalization of Mid-Market Rate pricing (Section 4.1.3, line 405), baseline optimization
problems (Section 5.1, lines 523–530; Section 6.1, line 590), forecasting and cost performance
metrics (Section 5.2, `eq27`–`eq30`, lines 533–546; lines 590, 607), and V2B priority dominance
over V2G Alone (Sections 6.1 and 6.5, line 886) of Canchen Jiang, Ariel Liebman, Bo Jie, and
Hao Wang, *Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of
Electric Vehicles Under Uncertainties* (`main.tex`,
`arXiv:2502.09290v2`). Concrete Section 6 market tariffs and strict baseline-separation witnesses
are formalized in `Papers/arxiv-2502.09290/MarketTariffsAndWitnesses.lean`.
## Main declarations
- **Mid-Market Rate pricing**: `Papers.arxiv_2502_09290.midMarketRate`,
  `Papers.arxiv_2502_09290.IsMidMarketETPrice`, `Papers.arxiv_2502_09290.midMarketRate_mem_Icc`,
  `Papers.arxiv_2502_09290.IsMidMarketETPrice.mem_Icc`,
  `Papers.arxiv_2502_09290.IsMidMarketETPrice.strict_between`.
- **Baselines & attainment**: `Papers.arxiv_2502_09290.IsChargeOnlyFeasible`,
  `Papers.arxiv_2502_09290.IsWithoutV2GFeasible`, `Papers.arxiv_2502_09290.IsWithoutETFeasible`,
  `Papers.arxiv_2502_09290.IsWithoutV2BFeasible`, `Papers.arxiv_2502_09290.IsV2BAloneFeasible`,
  `Papers.arxiv_2502_09290.IsV2BAloneNetworkFeasible`,
  `Papers.arxiv_2502_09290.IsV2GAloneFeasible`, `Papers.arxiv_2502_09290.IsETAloneFeasible`, plus
  closedness, compactness, and `exists_isMinOn_*` for `ChargeOnly`, `WithoutV2G`, `WithoutET`,
  `WithoutV2B`, `V2BAloneNetwork`, `V2GAlone`, and `ETAlone`.
- **Synergy & V2B dominance**: inclusion and minimum-cost ordering theorems,
  `Papers.arxiv_2502_09290.v2bShiftFromV2GAlone`,
  `Papers.arxiv_2502_09290.v2x_dominates_v2gAlone_TOU`,
  `Papers.arxiv_2502_09290.v2x_dominates_v2gAlone_TPT` (and Without-V2B redirection in
  `MarketTariffsAndWitnesses.lean`).
- **Performance metrics (`eq27`–`eq30`, lines 590, 607)**:
  `Papers.arxiv_2502_09290.relativeExtraCost`, `Papers.arxiv_2502_09290.reBdLoad`,
  `Papers.arxiv_2502_09290.rePV`, `Papers.arxiv_2502_09290.reEV`,
  `Papers.arxiv_2502_09290.costReductionFraction`, `Papers.arxiv_2502_09290.costReductionPercent`,
  `Papers.arxiv_2502_09290.marginalContribution`.

## Source correspondence

Corresponds to `main.tex` Sections 4.1.3 (line 405), 5.1 (lines 523–530), 5.2 (`eq27`–`eq30`,
lines 533–546), and 6 (lines 590, 607, 886); see `README.md#formalization-notes` for details on
the Section 5.1 `V2B Alone` network-variable note and the Section 4.1/4.3 notes.
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ### Mid-Market Rate local energy trading pricing (Section 4.1.3) -/

section MidMarketRate

/-- Mid-Market Rate local price `(buyPrice + sellPrice) / 2` (Section 4.1.3, line 405). -/
noncomputable def midMarketRate (buyPrice sellPrice : ℝ) : ℝ := (buyPrice + sellPrice) / 2

lemma midMarketRate_def (buyPrice sellPrice : ℝ) :
    midMarketRate buyPrice sellPrice = (buyPrice + sellPrice) / 2 := rfl

@[simp, grind =] lemma midMarketRate_apply (buyPrice sellPrice : ℝ) :
    midMarketRate buyPrice sellPrice = (buyPrice + sellPrice) / 2 := rfl

/-- When `sellPrice ≤ buyPrice`, `midMarketRate buyPrice sellPrice ∈ [sellPrice, buyPrice]`. -/
theorem midMarketRate_mem_Icc {buyPrice sellPrice : ℝ} (hle : sellPrice ≤ buyPrice) :
    sellPrice ≤ midMarketRate buyPrice sellPrice ∧ midMarketRate buyPrice sellPrice ≤ buyPrice := by
  rw [midMarketRate_apply]; exact ⟨by linarith, by linarith⟩

/-- Strict midpoint ordering: when `sellPrice < buyPrice`, `midMarketRate ∈ (sellPrice, buyPrice)`.
-/
theorem midMarketRate_mem_Ioo {buyPrice sellPrice : ℝ} (hlt : sellPrice < buyPrice) :
    sellPrice < midMarketRate buyPrice sellPrice ∧ midMarketRate buyPrice sellPrice < buyPrice := by
  rw [midMarketRate_apply]; exact ⟨by linarith, by linarith⟩

/-- Predicate asserting `S.etPrice t = midMarketRate (S.comm.touPrice t) (S.v2gPrice t)`. -/
def IsMidMarketETPrice {I N H : ℕ} (S : StackingParams I N H) : Prop :=
  ∀ t : Fin H, S.etPrice t = midMarketRate (S.comm.touPrice t) (S.v2gPrice t)

lemma isMidMarketETPrice_def {I N H : ℕ} (S : StackingParams I N H) :
    IsMidMarketETPrice S =
      (∀ t : Fin H, S.etPrice t = midMarketRate (S.comm.touPrice t) (S.v2gPrice t)) := rfl

@[simp, grind =] lemma isMidMarketETPrice_iff {I N H : ℕ} (S : StackingParams I N H) :
    IsMidMarketETPrice S ↔
      ∀ t : Fin H, S.etPrice t = midMarketRate (S.comm.touPrice t) (S.v2gPrice t) := Iff.rfl

/-- Under `IsMidMarketETPrice S` and `S.v2gPrice t ≤ S.comm.touPrice t`, `S.etPrice t` lies
between wholesale V2G and retail TOU prices. -/
theorem IsMidMarketETPrice.mem_Icc {I N H : ℕ} {S : StackingParams I N H}
    (hET : IsMidMarketETPrice S) {t : Fin H} (hle : S.v2gPrice t ≤ S.comm.touPrice t) :
    S.v2gPrice t ≤ S.etPrice t ∧ S.etPrice t ≤ S.comm.touPrice t := by
  rw [hET t]; exact midMarketRate_mem_Icc hle

/-- Strict price ordering under `IsMidMarketETPrice S` and `S.v2gPrice t < S.comm.touPrice t`. -/
theorem IsMidMarketETPrice.strict_between {I N H : ℕ} {S : StackingParams I N H}
    (hET : IsMidMarketETPrice S) {t : Fin H} (hlt : S.v2gPrice t < S.comm.touPrice t) :
    S.v2gPrice t < S.etPrice t ∧ S.etPrice t < S.comm.touPrice t := by
  rw [hET t]; exact midMarketRate_mem_Ioo hlt

end MidMarketRate

/-! ### Baseline optimization problems, closedness, compactness, and attainment -/

section Baselines

variable {I N H : ℕ}

/-- Charge-only baseline feasibility (Section 6.1, line 590): `IsVSCoupledFeasible S X` with
EV discharging, V2B, V2G, and local energy trading all disabled. -/
def IsChargeOnlyFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsVSCoupledFeasible S X ∧ X.comm.pEVd = 0 ∧ X.pV2B = 0 ∧ X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0

lemma isChargeOnlyFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsChargeOnlyFeasible S X = (IsVSCoupledFeasible S X ∧
      X.comm.pEVd = 0 ∧ X.pV2B = 0 ∧ X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0) := rfl
@[simp, grind =] lemma isChargeOnlyFeasible_iff (S : StackingParams I N H)
    (X : StackingVars I N H) : IsChargeOnlyFeasible S X ↔ IsVSCoupledFeasible S X ∧
      X.comm.pEVd = 0 ∧ X.pV2B = 0 ∧ X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 := Iff.rfl

/-- Supplementary baseline omitting V2G (`p_{\mathrm{V2G}} = 0`) (Section 5.1, line 530). -/
def IsWithoutV2GFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsVSCoupledFeasible S X ∧ X.pV2G = 0
lemma isWithoutV2GFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsWithoutV2GFeasible S X = (IsVSCoupledFeasible S X ∧ X.pV2G = 0) := rfl
@[simp, grind =] lemma isWithoutV2GFeasible_iff (S : StackingParams I N H)
    (X : StackingVars I N H) :
    IsWithoutV2GFeasible S X ↔ IsVSCoupledFeasible S X ∧ X.pV2G = 0 := Iff.rfl

/-- Supplementary baseline omitting ET (`p_{\mathrm{ETs}} = 0`, `p_{\mathrm{ETb}} = 0`)
(Section 5.1, line 530). -/
def IsWithoutETFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsVSCoupledFeasible S X ∧ X.pETs = 0 ∧ X.pETb = 0
lemma isWithoutETFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsWithoutETFeasible S X = (IsVSCoupledFeasible S X ∧ X.pETs = 0 ∧ X.pETb = 0) := rfl
@[simp, grind =] lemma isWithoutETFeasible_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsWithoutETFeasible S X ↔ IsVSCoupledFeasible S X ∧ X.pETs = 0 ∧ X.pETb = 0 := Iff.rfl

/-- Unnetworked V2B Alone baseline feasibility (Section 5.1, line 527). -/
def IsV2BAloneFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsCommunityFeasible S.comm X.comm ∧ (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
  X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧ IsV2BPriorityCoupled S X ∧
  (∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t) ∧
  (∀ i t, X.comm.pGrid i t = -X.comm.pRcEx i t)

lemma isV2BAloneFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2BAloneFeasible S X =
      (IsCommunityFeasible S.comm X.comm ∧ (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
      X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧ IsV2BPriorityCoupled S X ∧
      (∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t) ∧
      (∀ i t, X.comm.pGrid i t = -X.comm.pRcEx i t)) := rfl
@[simp, grind =] lemma isV2BAloneFeasible_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2BAloneFeasible S X ↔
      IsCommunityFeasible S.comm X.comm ∧ (∀ i t, 0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i) ∧
      X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧ IsV2BPriorityCoupled S X ∧
      (∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t) ∧
      (∀ i t, X.comm.pGrid i t = -X.comm.pRcEx i t) := Iff.rfl

private lemma rcEx_nonpos_of_v2b_abs {S : StackingParams I N H} {X : StackingVars I N H}
    (hC : IsCommunityFeasible S.comm X.comm) (hV2B : IsV2BPriorityCoupled S X)
    (hpos : ∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t)
    (i : Fin I) (t : Fin H) : X.comm.pRcEx i t ≤ 0 := by
  have hrc := hC.rc_export_eq i t; have hpv := hC.pv_balance i t
  rcases le_or_gt (X.comm.pEVEx i t) 0 with hle | hp
  · linarith
  · have heq := hpos i t hp; have hv := hV2B i t
    rw [v2bPriorityTarget_apply] at hv; simp only [hp, ↓reduceIte] at hv
    have hbd : X.pV2B i t ≤ S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t := by
      rw [hv]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith

/-- Under `IsV2BAloneFeasible S X`, every community has nonpositive `p_{\mathrm{Rc,Ex}}`. -/
theorem IsV2BAloneFeasible.rcEx_nonpos {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsV2BAloneFeasible S X) (i : Fin I) (t : Fin H) : X.comm.pRcEx i t ≤ 0 :=
  rcEx_nonpos_of_v2b_abs h.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 i t

/-- Network-constrained V2B Alone baseline feasibility. -/
def IsV2BAloneNetworkFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsVSCoupledFeasible S X ∧ X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧
  (∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t)
lemma isV2BAloneNetworkFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2BAloneNetworkFeasible S X = (IsVSCoupledFeasible S X ∧ X.pV2G = 0 ∧ X.pETs = 0 ∧
      X.pETb = 0 ∧ (∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t)) := rfl
@[simp, grind =] lemma isV2BAloneNetworkFeasible_iff (S : StackingParams I N H)
    (X : StackingVars I N H) : IsV2BAloneNetworkFeasible S X ↔ IsVSCoupledFeasible S X ∧
      X.pV2G = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧
      (∀ i t, 0 < X.comm.pEVEx i t → X.comm.pEVEx i t = X.pV2B i t) := Iff.rfl

/-- V2G Alone baseline feasibility (Section 5.1, line 526), with `yBin = 0`. -/
def IsV2GAloneFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
  IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧
  X.yBin = 0 ∧ (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
  (∀ i t, if 0 < X.comm.pEVEx i t then
      X.pV2G i t = X.comm.pEVEx i t ∧
      X.comm.pGrid i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
    else X.pV2G i t = 0 ∧ X.comm.pGrid i t =
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t)

lemma isV2GAloneFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2GAloneFeasible S X =
      (IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧
      X.yBin = 0 ∧ (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, if 0 < X.comm.pEVEx i t then X.pV2G i t = X.comm.pEVEx i t ∧
          X.comm.pGrid i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
        else X.pV2G i t = 0 ∧ X.comm.pGrid i t =
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t)) := rfl
@[simp, grind =] lemma isV2GAloneFeasible_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2GAloneFeasible S X ↔
      IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.pETs = 0 ∧ X.pETb = 0 ∧
      X.yBin = 0 ∧ (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, if 0 < X.comm.pEVEx i t then X.pV2G i t = X.comm.pEVEx i t ∧
          X.comm.pGrid i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
        else X.pV2G i t = 0 ∧ X.comm.pGrid i t =
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t) := Iff.rfl

/-- Energy Trading Alone baseline feasibility (Section 5.1, line 528; Section 4.1.3, line 410),
enforcing no simultaneous buying and selling (`pETs i t * pETb i t = 0`) and `yBin = 0`. -/
def IsETAloneFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
  IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.pV2G = 0 ∧ X.yBin = 0 ∧
  (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
  (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧ (∀ t, etMarketBalance X t) ∧
  (∀ i t, X.pETs i t * X.pETb i t = 0) ∧
  (∀ i t, if 0 < X.comm.pEVEx i t then
      X.pETs i t = X.comm.pEVEx i t ∧
      X.comm.pGrid i t + X.pETb i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
    else X.pETs i t = 0 ∧ X.comm.pGrid i t + X.pETb i t =
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t)

lemma isETAloneFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsETAloneFeasible S X =
      (IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.pV2G = 0 ∧ X.yBin = 0 ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧ (∀ t, etMarketBalance X t) ∧
      (∀ i t, X.pETs i t * X.pETb i t = 0) ∧
      (∀ i t, if 0 < X.comm.pEVEx i t then X.pETs i t = X.comm.pEVEx i t ∧
          X.comm.pGrid i t + X.pETb i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
        else X.pETs i t = 0 ∧ X.comm.pGrid i t + X.pETb i t =
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t)) := rfl
@[simp, grind =] lemma isETAloneFeasible_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsETAloneFeasible S X ↔
      IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.pV2G = 0 ∧ X.yBin = 0 ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧ (∀ t, etMarketBalance X t) ∧
      (∀ i t, X.pETs i t * X.pETb i t = 0) ∧
      (∀ i t, if 0 < X.comm.pEVEx i t then X.pETs i t = X.comm.pEVEx i t ∧
          X.comm.pGrid i t + X.pETb i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
        else X.pETs i t = 0 ∧ X.comm.pGrid i t + X.pETb i t =
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t) := Iff.rfl

/-- Supplementary baseline omitting V2B (`p_{\mathrm{V2B}} = 0`, V2G + Energy Trading active)
(Section 5.1, line 530; Sections 6.1 and 6.3, lines 613–615, 748–768), with `yBin = 0`. -/
def IsWithoutV2BFeasible (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
  IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.yBin = 0 ∧
  (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
  (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
  (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧ (∀ t, etMarketBalance X t) ∧
  (∀ i t, (X.pV2G i t + X.pETs i t) * X.pETb i t = 0) ∧
  (∀ i t, if 0 < X.comm.pEVEx i t then
      X.pV2G i t + X.pETs i t = X.comm.pEVEx i t ∧
      X.comm.pGrid i t + X.pETb i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
    else X.pV2G i t + X.pETs i t = 0 ∧ X.comm.pGrid i t + X.pETb i t =
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t)

lemma isWithoutV2BFeasible_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsWithoutV2BFeasible S X =
      (IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.yBin = 0 ∧
      (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧ (∀ t, etMarketBalance X t) ∧
      (∀ i t, (X.pV2G i t + X.pETs i t) * X.pETb i t = 0) ∧
      (∀ i t, if 0 < X.comm.pEVEx i t then X.pV2G i t + X.pETs i t = X.comm.pEVEx i t ∧
          X.comm.pGrid i t + X.pETb i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
        else X.pV2G i t + X.pETs i t = 0 ∧ X.comm.pGrid i t + X.pETb i t =
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t)) := rfl
@[simp, grind =] lemma isWithoutV2BFeasible_iff (S : StackingParams I N H)
    (X : StackingVars I N H) : IsWithoutV2BFeasible S X ↔
      IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder ∧ X.pV2B = 0 ∧ X.yBin = 0 ∧
      (∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i) ∧
      (∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i) ∧
      (∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i) ∧ (∀ t, etMarketBalance X t) ∧
      (∀ i t, (X.pV2G i t + X.pETs i t) * X.pETb i t = 0) ∧
      (∀ i t, if 0 < X.comm.pEVEx i t then X.pV2G i t + X.pETs i t = X.comm.pEVEx i t ∧
          X.comm.pGrid i t + X.pETb i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t
        else X.pV2G i t + X.pETs i t = 0 ∧ X.comm.pGrid i t + X.pETb i t =
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t) := Iff.rfl

private lemma if_pos_export_eq_iff (a b c bd : ℝ) :
    (if 0 < c then a = c ∧ b = bd else a = 0 ∧ b = bd - c) ↔
      a = max c 0 ∧ b = bd - min c 0 := by
  by_cases h : 0 < c
  · simp [h, max_eq_left h.le, min_eq_right h.le]
  · have hle : c ≤ 0 := not_lt.mp h
    simp [h, max_eq_right hle, min_eq_left hle]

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

private lemma isClosed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma isClosed_binary {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : IsClosed {x : α | Optimization.IsBinary (f x)} := by
  simp only [Optimization.isBinary_iff]
  exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)

private lemma isClosed_etMarketBalance_eval :
    IsClosed {X : StackingVars I N H | ∀ t, etMarketBalance X t} := by
  simp only [etMarketBalance_iff]
  exact isClosed_forall _ fun t ↦
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)
      (continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop)

private lemma isClosed_exportSplit {f g : StackingVars I N H → Fin I → Fin H → ℝ}
    (hf : ∀ i t, Continuous fun X ↦ f X i t) (hg : ∀ i t, Continuous fun X ↦ g X i t)
    (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | ∀ i t,
      f X i t = max (X.comm.pEVEx i t) 0 ∧
      g X i t = (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) -
        min (X.comm.pEVEx i t) 0} := by
  refine isClosed_forall₂ _ fun i t ↦ (isClosed_eq (hf i t) ?_).inter
    (isClosed_eq (hg i t) ?_)
  · exact (continuous_apply t |>.comp (continuous_apply i |>.comp continuous_pEVEx)).max
      continuous_const
  · exact (by fun_prop : Continuous fun X : StackingVars I N H ↦
      S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t).sub
      ((continuous_apply t |>.comp (continuous_apply i |>.comp continuous_pEVEx)).min
        continuous_const)

private lemma isClosed_communityFeederAnchored (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H |
      IsCommunityFeasible S.comm X.comm ∧
      IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      IsSubstationAnchored S.feeder X.feeder} := by
  have hcomm : IsClosed {X : StackingVars I N H | IsCommunityFeasible S.comm X.comm} := by
    simp only [isCommunityFeasible_iff]
    refine isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun u t ↦ ?_) ?_
    · by_cases hp : IsParked S.comm u t
      · simp only [hp, true_imp_iff]
        have hprev : Continuous fun X : StackingVars I N H ↦ evSocPrev S.comm X.comm u t := by
          simp only [evSocPrev_apply]; split_ifs <;> [exact continuous_const; fun_prop]
        refine isClosed_eq (by fun_prop) ((hprev.add ?_).sub ?_) <;> fun_prop
      · simp only [hp, false_imp_iff]; exact isClosed_univ
    refine isClosed_and (α := StackingVars I N H) (isClosed_forall _ fun u ↦ isClosed_eq
      (by fun_prop) continuous_const) (isClosed_and (α := StackingVars I N H)
      (isClosed_forall₂ _ fun u t ↦
        isClosed_Icc_map (by fun_prop) continuous_const continuous_const)
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun u t ↦ isClosed_Icc_map
      (by fun_prop) continuous_const (by fun_prop)) (isClosed_and (α := StackingVars I N H)
      (isClosed_forall₂ _ fun u t ↦ isClosed_Icc_map (by fun_prop) continuous_const (by fun_prop))
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun u t ↦
        isClosed_binary (f := fun X : StackingVars I N H ↦ X.comm.xBin u t) (by fun_prop)) ?_))))
    refine isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun u t ↦ ?_) ?_
    · by_cases hp : IsParked S.comm u t
      · simp only [hp, not_true_eq_false, false_imp_iff]; exact isClosed_univ
      · simp only [hp, not_false_eq_true, true_imp_iff]
        exact (isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const)
    refine isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_eq
      (by fun_prop) (continuous_finsetSum (evSet S.comm i) fun u _ ↦ by fun_prop))
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ ?_) ?_)
    · have hprev : Continuous fun X : StackingVars I N H ↦ tempPrev S.comm X.comm i t := by
        simp only [tempPrev_apply]; split_ifs <;> [exact continuous_const; fun_prop]
      refine isClosed_eq (by fun_prop) ?_; simp only [hvacRcStep_apply, Dynamics.rcStep_apply]
      fun_prop
    exact isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_Icc_map
      (by fun_prop) continuous_const continuous_const) (isClosed_and (α := StackingVars I N H)
      (isClosed_forall₂ _ fun i t ↦
        isClosed_Icc_map (by fun_prop) continuous_const continuous_const)
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_Icc_map
      (by fun_prop) continuous_const continuous_const) (isClosed_and (α := StackingVars I N H)
      (isClosed_forall₂ _ fun i t ↦
        isClosed_Icc_map (by fun_prop) continuous_const continuous_const)
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_le
      continuous_const (by fun_prop)) (isClosed_forall₂ _ fun i t ↦
      isClosed_eq (by fun_prop) (by fun_prop))))))
  refine isClosed_and (α := StackingVars I N H) hcomm (isClosed_and (α := StackingVars I N H) ?_ ?_)
  · simp only [isDistFlowFeeder_iff]
    exact isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_eq
      (by fun_prop) (by fun_prop)) (isClosed_and (α := StackingVars I N H)
      (isClosed_forall₂ _ fun k t ↦
        isClosed_Icc_map (by fun_prop) continuous_const continuous_const)
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_eq
      (by fun_prop) (by fun_prop)) (isClosed_and (α := StackingVars I N H)
      (isClosed_forall₂ _ fun k t ↦
        isClosed_Icc_map (by fun_prop) continuous_const continuous_const)
      (isClosed_and (α := StackingVars I N H) (isClosed_forall₂ _ fun i t ↦ isClosed_eq
      (by fun_prop) (by fun_prop)) (isClosed_forall₂ _ fun k t ↦
        isClosed_Icc_map (by fun_prop) continuous_const continuous_const)))))
  · simp only [isSubstationAnchored_iff]
    exact isClosed_forall _ fun t ↦ isClosed_eq (by fun_prop) continuous_const

private noncomputable def evalEvTerm (S : StackingParams I N H) (u : Fin N) : ℝ :=
  S.comm.maxCharge u + S.comm.maxDischarge u + |S.comm.minSoc u| + |S.comm.maxSoc u|

private noncomputable def evalCommTerm (S : StackingParams I N H) (i : Fin I) : ℝ :=
  |S.comm.minAC i| + |S.comm.maxAC i| + |S.comm.minTemp i| + |S.comm.maxTemp i| +
    S.comm.maxGrid i + S.maxV2B i + S.maxV2G i + S.maxETs i + S.maxETb i +
    ∑ t : Fin H, (S.comm.maxRenew i t + S.comm.bdLoad i t)

private noncomputable def evalFeedTerm (S : StackingParams I N H) (k : Fin (I + 1)) : ℝ :=
  |S.feeder.minP k| + |S.feeder.maxP k| + |S.feeder.minQ k| + |S.feeder.maxQ k| +
    |S.feeder.minV k| + |S.feeder.maxV k|

private noncomputable def evalRadius (S : StackingParams I N H) : ℝ :=
  1 + (∑ u : Fin N, evalEvTerm S u) + (∑ i : Fin I, evalCommTerm S i) +
    (∑ k : Fin (I + 1), evalFeedTerm S k)

private lemma evalRadius_parts {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    1 ≤ evalRadius S ∧ (∀ u, evalEvTerm S u ≤ evalRadius S) ∧
    (∀ i, evalCommTerm S i ≤ evalRadius S) ∧ (∀ k, evalFeedTerm S k ≤ evalRadius S) ∧
    (∀ u, 0 ≤ evalEvTerm S u) ∧ (∀ i, 0 ≤ evalCommTerm S i) ∧
    (∀ k, 0 ≤ evalFeedTerm S k) := by
  have hev_nn : ∀ u, 0 ≤ evalEvTerm S u := fun u ↦ by
    have := hS.comm_physical.maxCharge_nonneg u; have := hS.comm_physical.maxDischarge_nonneg u
    dsimp [evalEvTerm]; positivity
  have hcomm_nn : ∀ i, 0 ≤ evalCommTerm S i := fun i ↦ by
    have hP := hS.comm_physical; have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i
    have := hS.maxV2G_nonneg i; have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i
    have ht : 0 ≤ ∑ t : Fin H, (S.comm.maxRenew i t + S.comm.bdLoad i t) :=
      Finset.sum_nonneg fun t _ ↦ add_nonneg (hP.maxRenew_nonneg i t) (hP.bdLoad_nonneg i t)
    dsimp [evalCommTerm]; positivity
  have hfeed_nn : ∀ k, 0 ≤ evalFeedTerm S k := fun k ↦ by dsimp [evalFeedTerm]; positivity
  have hev : 0 ≤ ∑ u : Fin N, evalEvTerm S u := Finset.sum_nonneg fun u _ ↦ hev_nn u
  have hcomm : 0 ≤ ∑ i : Fin I, evalCommTerm S i := Finset.sum_nonneg fun i _ ↦ hcomm_nn i
  have hfeed : 0 ≤ ∑ k : Fin (I + 1), evalFeedTerm S k := Finset.sum_nonneg fun k _ ↦ hfeed_nn k
  refine ⟨by dsimp [evalRadius]; linarith, fun u ↦ ?_, fun i ↦ ?_, fun k ↦ ?_,
    hev_nn, hcomm_nn, hfeed_nn⟩
  · have := Finset.single_le_sum (fun v _ ↦ hev_nn v) (Finset.mem_univ u)
    dsimp [evalRadius]; linarith
  · have := Finset.single_le_sum (fun j _ ↦ hcomm_nn j) (Finset.mem_univ i)
    dsimp [evalRadius]; linarith
  · have := Finset.single_le_sum (fun j _ ↦ hfeed_nn j) (Finset.mem_univ k)
    dsimp [evalRadius]; linarith

private lemma evalComm_parts_le_evalRadius {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (i : Fin I) :
    |S.comm.minAC i| + |S.comm.maxAC i| ≤ evalRadius S ∧
    |S.comm.minTemp i| + |S.comm.maxTemp i| ≤ evalRadius S ∧ S.comm.maxGrid i ≤ evalRadius S ∧
    (∀ t : Fin H, S.comm.maxRenew i t + S.comm.bdLoad i t ≤ evalRadius S) ∧
    S.maxV2G i ≤ evalRadius S ∧ S.maxETs i ≤ evalRadius S ∧ S.maxETb i ≤ evalRadius S := by
  have hP := hS.comm_physical; have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i
  have := hS.maxV2G_nonneg i; have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i
  have ht : 0 ≤ ∑ t : Fin H, (S.comm.maxRenew i t + S.comm.bdLoad i t) :=
    Finset.sum_nonneg fun t _ ↦ add_nonneg (hP.maxRenew_nonneg i t) (hP.bdLoad_nonneg i t)
  have hle := (evalRadius_parts hS).2.2.1 i; dsimp [evalCommTerm] at hle
  have := abs_nonneg (S.comm.minAC i); have := abs_nonneg (S.comm.maxAC i)
  have := abs_nonneg (S.comm.minTemp i); have := abs_nonneg (S.comm.maxTemp i)
  refine ⟨by linarith, by linarith, by linarith, fun t ↦ ?_, by linarith, by linarith, by linarith⟩
  have hs := Finset.single_le_sum (fun s _ ↦ add_nonneg (hP.maxRenew_nonneg i s)
    (hP.bdLoad_nonneg i s)) (Finset.mem_univ t)
  linarith

private lemma mem_matBox_eval {A B : Type*} {R : ℝ} {f : A → B → ℝ} (hf : ∀ a b, |f a b| ≤ R) :
    f ∈ Set.pi Set.univ fun _ : A ↦ Set.pi Set.univ fun _ : B ↦ Set.Icc (-R) R :=
  fun a _ b _ ↦ abs_le.mp (hf a b)

private lemma abs_le_of_Icc_eval {x lo hi R : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hR : |lo| + |hi| ≤ R) :
    |x| ≤ R :=
  (abs_le.mpr ⟨by linarith [neg_abs_le lo, abs_nonneg hi],
    by linarith [le_abs_self hi, abs_nonneg lo]⟩).trans hR

private lemma abs_le_of_nonneg_le_eval {x hi R : ℝ} (h : 0 ≤ x ∧ x ≤ hi) (hR : hi ≤ R) :
    |x| ≤ R := by rw [abs_of_nonneg h.1]; exact h.2.trans hR

private lemma isCompact_of_feasible_sub {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) {P : StackingVars I N H → Prop}
    (hclosed : IsClosed {X : StackingVars I N H | P X})
    (hcore : ∀ X, P X →
      IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
      (∀ i t, |X.pV2B i t| ≤ evalRadius S) ∧ (∀ i t, |X.pV2G i t| ≤ evalRadius S) ∧
      (∀ i t, |X.pETs i t| ≤ evalRadius S) ∧ (∀ i t, |X.pETb i t| ≤ evalRadius S) ∧
      (∀ i t, |X.yBin i t| ≤ evalRadius S)) :
    IsCompact {X : StackingVars I N H | P X} := by
  let R : ℝ := evalRadius S
  let matBox (A B : Type) : Set (A → B → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  let boxN := matBox (Fin N) (Fin H); let boxI := matBox (Fin I) (Fin H)
  let boxI1 := matBox (Fin (I + 1)) (Fin H)
  let Kcoords : Set (StackingVarsCoords I N H) :=
    (boxN ×ˢ boxN ×ˢ boxN ×ˢ boxN) ×ˢ (boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI) ×ˢ
    (boxI1 ×ˢ boxI1 ×ˢ boxI1) ×ˢ (boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI ×ˢ boxI)
  have hbox : ∀ (A B : Type), IsCompact (matBox A B) := fun _ _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hN := hbox (Fin N) (Fin H); have hI := hbox (Fin I) (Fin H)
  have hI1 := hbox (Fin (I + 1)) (Fin H)
  have hKpre : IsCompact ((stackingVarsHomeomorph I N H) ⁻¹' Kcoords) :=
    (stackingVarsHomeomorph I N H).isCompact_preimage.mpr
      ((hN.prod (hN.prod (hN.prod hN))).prod (((hI.prod (hI.prod (hI.prod (hI.prod (hI.prod
      hI))))).prod ((hI1.prod (hI1.prod hI1)).prod (hI.prod (hI.prod (hI.prod (hI.prod hI))))))))
  have hP := hS.comm_physical
  obtain ⟨h1_le, hev_to_R, hcomm_to_R, hfeed_to_R, hev_nn, hcomm_nn, hfeed_nn⟩ :=
    evalRadius_parts hS
  have hev_sum : 0 ≤ ∑ u, evalEvTerm S u := Finset.sum_nonneg fun u _ ↦ hev_nn u
  have hcomm_sum : 0 ≤ ∑ i, evalCommTerm S i := Finset.sum_nonneg fun i _ ↦ hcomm_nn i
  have hfeed_sum : 0 ≤ ∑ k, evalFeedTerm S k := Finset.sum_nonneg fun k _ ↦ hfeed_nn k
  refine hKpre.of_isClosed_subset hclosed fun X hX ↦ ?_
  obtain ⟨hC, hF, hV2B, hV2G, hETs, hETb, hY⟩ := hcore X hX
  have hpEVEx_sum : ∀ i t, |X.comm.pEVEx i t| ≤ ∑ u : Fin N, evalEvTerm S u := fun i t ↦ by
    rw [hC.ev_export_eq i t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg hev_nn))
    have hc : |X.comm.pEVc u t| ≤ S.comm.maxCharge u := by
      obtain ⟨h0, h1⟩ := hC.ev_charge_bounds u t; rw [abs_of_nonneg h0]
      exact h1.trans (mul_le_of_le_one_right (hP.maxCharge_nonneg u)
        (sub_le_self 1 (hC.xBin_isBinary u t).nonneg))
    have hd : |X.comm.pEVd u t| ≤ S.comm.maxDischarge u := by
      obtain ⟨h0, h1⟩ := hC.ev_discharge_bounds u t; rw [abs_of_nonneg h0]
      exact h1.trans (mul_le_of_le_one_right (hP.maxDischarge_nonneg u)
        (hC.xBin_isBinary u t).le_one)
    dsimp [evalEvTerm]; linarith [abs_sub (X.comm.pEVd u t) (X.comm.pEVc u t),
      abs_nonneg (S.comm.minSoc u), abs_nonneg (S.comm.maxSoc u)]
  have hevR : ∀ u t, |X.comm.pEVc u t| ≤ R ∧ |X.comm.pEVd u t| ≤ R ∧ |X.comm.bEV u t| ≤ R ∧
      |X.comm.xBin u t| ≤ R := fun u t ↦ by
    have hR := hev_to_R u; have := hP.maxCharge_nonneg u; have := hP.maxDischarge_nonneg u
    obtain ⟨h0c, h1c⟩ := hC.ev_charge_bounds u t; obtain ⟨h0d, h1d⟩ := hC.ev_discharge_bounds u t
    have hc := h1c.trans (mul_le_of_le_one_right (hP.maxCharge_nonneg u)
      (sub_le_self 1 (hC.xBin_isBinary u t).nonneg))
    have hd := h1d.trans (mul_le_of_le_one_right (hP.maxDischarge_nonneg u)
      (hC.xBin_isBinary u t).le_one)
    have := abs_nonneg (S.comm.minSoc u); have := abs_nonneg (S.comm.maxSoc u)
    dsimp [evalEvTerm] at hR
    exact ⟨abs_le_of_nonneg_le_eval ⟨h0c, hc⟩ (by linarith),
      abs_le_of_nonneg_le_eval ⟨h0d, hd⟩ (by linarith),
      abs_le_of_Icc_eval (hC.ev_soc_bounds u t) (by linarith),
      (abs_le.mpr ⟨by linarith [(hC.xBin_isBinary u t).nonneg],
        (hC.xBin_isBinary u t).le_one⟩).trans h1_le⟩
  have hpRcExR : ∀ i t, |X.comm.pRcEx i t| ≤ R := fun i t ↦ by
    rw [hC.rc_export_eq i t]; obtain ⟨h0r, _⟩ := hC.renew_bounds i t
    have := abs_le_of_Icc_eval (hC.ac_bounds i t) le_rfl
    have := abs_sub (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
    have h2 := abs_sub (S.comm.bdLoad i t + X.comm.pAC i t) (X.comm.pRenew i t)
    have h3 := abs_add_le (S.comm.bdLoad i t) (X.comm.pAC i t)
    rw [abs_of_nonneg h0r] at h2; rw [abs_of_nonneg (hP.bdLoad_nonneg i t)] at h3
    have := hpEVEx_sum i t; have := Finset.single_le_sum (fun j _ ↦ hcomm_nn j) (Finset.mem_univ i)
    have := Finset.single_le_sum (fun s _ ↦ add_nonneg (hP.maxRenew_nonneg i s)
      (hP.bdLoad_nonneg i s)) (Finset.mem_univ t)
    have := hP.maxGrid_nonneg i; have := hS.maxV2B_nonneg i; have := hS.maxV2G_nonneg i
    have := hS.maxETs_nonneg i; have := hS.maxETb_nonneg i; dsimp [R, evalRadius, evalCommTerm] at *
    linarith [abs_nonneg (S.comm.minTemp i), abs_nonneg (S.comm.maxTemp i)]
  have hfeedR : ∀ k t, |X.feeder.pFlow k t| ≤ R ∧ |X.feeder.qFlow k t| ≤ R ∧
      |X.feeder.voltage k t| ≤ R := fun k t ↦ by
    have hR := hfeed_to_R k; dsimp [evalFeedTerm] at hR
    have := abs_nonneg (S.feeder.minP k); have := abs_nonneg (S.feeder.maxP k)
    have := abs_nonneg (S.feeder.minQ k); have := abs_nonneg (S.feeder.maxQ k)
    have := abs_nonneg (S.feeder.minV k); have := abs_nonneg (S.feeder.maxV k)
    exact ⟨abs_le_of_Icc_eval (hF.pFlow_bounds k t) (by linarith),
      abs_le_of_Icc_eval (hF.qFlow_bounds k t) (by linarith),
      abs_le_of_Icc_eval (hF.voltage_bounds k t) (by linarith)⟩
  rw [Set.mem_preimage, stackingVarsHomeomorph_apply]
  exact ⟨⟨mem_matBox_eval fun u t ↦ (hevR u t).1, mem_matBox_eval fun u t ↦ (hevR u t).2.1,
      mem_matBox_eval fun u t ↦ (hevR u t).2.2.1, mem_matBox_eval fun u t ↦ (hevR u t).2.2.2⟩,
    ⟨mem_matBox_eval fun i t ↦ (hpEVEx_sum i t).trans (by dsimp [R, evalRadius]; linarith),
      mem_matBox_eval fun i t ↦ abs_le_of_Icc_eval (hC.ac_bounds i t)
        (evalComm_parts_le_evalRadius hS i).1,
      mem_matBox_eval fun i t ↦ abs_le_of_Icc_eval (hC.temp_bounds i t)
        (evalComm_parts_le_evalRadius hS i).2.1,
      mem_matBox_eval fun i t ↦ abs_le_of_nonneg_le_eval (hC.renew_bounds i t)
        (by have := (evalComm_parts_le_evalRadius hS i).2.2.2.1 t; linarith [hP.bdLoad_nonneg i t]),
      mem_matBox_eval fun i t ↦ abs_le_of_nonneg_le_eval (hC.grid_bounds i t)
        (evalComm_parts_le_evalRadius hS i).2.2.1,
      mem_matBox_eval hpRcExR⟩,
    ⟨mem_matBox_eval fun k t ↦ (hfeedR k t).1, mem_matBox_eval fun k t ↦ (hfeedR k t).2.1,
      mem_matBox_eval fun k t ↦ (hfeedR k t).2.2⟩,
    ⟨mem_matBox_eval hV2B, mem_matBox_eval hV2G, mem_matBox_eval hETs,
      mem_matBox_eval hETb, mem_matBox_eval hY⟩⟩

/-- Closedness of `{X | IsChargeOnlyFeasible S X}` under physical parameters. -/
theorem isClosed_chargeOnlyFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsClosed {X : StackingVars I N H | IsChargeOnlyFeasible S X} := by
  have heq : {X : StackingVars I N H | IsChargeOnlyFeasible S X} =
      {X | IsVSCoupledFeasible S X} ∩ ({X | X.comm.pEVd = 0} ∩ {X | X.pV2B = 0} ∩
        {X | X.pV2G = 0} ∩ {X | X.pETs = 0} ∩ {X | X.pETb = 0}) := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isChargeOnlyFeasible_iff, and_assoc]
  rw [heq]; exact (isClosed_vsCoupledFeasible hS).inter (((((isClosed_eq continuous_pEVd
    continuous_const).inter (isClosed_eq continuous_pV2B continuous_const)).inter
    (isClosed_eq continuous_pV2G continuous_const)).inter (isClosed_eq continuous_pETs
    continuous_const)).inter (isClosed_eq continuous_pETb continuous_const))

/-- Compactness of `{X | IsChargeOnlyFeasible S X}` under physical parameters. -/
theorem isCompact_chargeOnlyFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsChargeOnlyFeasible S X} :=
  (isCompact_vsCoupledFeasible hS).of_isClosed_subset (isClosed_chargeOnlyFeasible hS) fun _ h ↦ h.1

/-- Global TOU minimum attainment for `IsChargeOnlyFeasible S`. -/
theorem exists_isMinOn_chargeOnly_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsChargeOnlyFeasible S X}.Nonempty) :
    ∃ X, IsChargeOnlyFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsChargeOnlyFeasible S X} X :=
  (isCompact_chargeOnlyFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsChargeOnlyFeasible S`. -/
theorem exists_isMinOn_chargeOnly_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsChargeOnlyFeasible S X}.Nonempty) :
    ∃ X, IsChargeOnlyFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsChargeOnlyFeasible S X} X :=
  (isCompact_chargeOnlyFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

/-- Closedness of `{X | IsWithoutV2GFeasible S X}` under physical parameters. -/
theorem isClosed_withoutV2GFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsClosed {X : StackingVars I N H | IsWithoutV2GFeasible S X} := by
  have heq : {X : StackingVars I N H | IsWithoutV2GFeasible S X} =
      {X | IsVSCoupledFeasible S X} ∩ {X | X.pV2G = 0} := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isWithoutV2GFeasible_iff]
  rw [heq]
  exact (isClosed_vsCoupledFeasible hS).inter (isClosed_eq continuous_pV2G continuous_const)

/-- Compactness of `{X | IsWithoutV2GFeasible S X}` under physical parameters. -/
theorem isCompact_withoutV2GFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsWithoutV2GFeasible S X} :=
  (isCompact_vsCoupledFeasible hS).of_isClosed_subset (isClosed_withoutV2GFeasible hS) fun _ h ↦ h.1

/-- Global TOU minimum attainment for `IsWithoutV2GFeasible S`. -/
theorem exists_isMinOn_withoutV2G_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsWithoutV2GFeasible S X}.Nonempty) :
    ∃ X, IsWithoutV2GFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsWithoutV2GFeasible S X} X :=
  (isCompact_withoutV2GFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsWithoutV2GFeasible S`. -/
theorem exists_isMinOn_withoutV2G_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsWithoutV2GFeasible S X}.Nonempty) :
    ∃ X, IsWithoutV2GFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsWithoutV2GFeasible S X} X :=
  (isCompact_withoutV2GFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

/-- Closedness of `{X | IsWithoutETFeasible S X}` under physical parameters. -/
theorem isClosed_withoutETFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsClosed {X : StackingVars I N H | IsWithoutETFeasible S X} := by
  have heq : {X : StackingVars I N H | IsWithoutETFeasible S X} =
      {X | IsVSCoupledFeasible S X} ∩ ({X | X.pETs = 0} ∩ {X | X.pETb = 0}) := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isWithoutETFeasible_iff]
  rw [heq]; exact (isClosed_vsCoupledFeasible hS).inter ((isClosed_eq continuous_pETs
    continuous_const).inter (isClosed_eq continuous_pETb continuous_const))

/-- Compactness of `{X | IsWithoutETFeasible S X}` under physical parameters. -/
theorem isCompact_withoutETFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsWithoutETFeasible S X} :=
  (isCompact_vsCoupledFeasible hS).of_isClosed_subset (isClosed_withoutETFeasible hS) fun _ h ↦ h.1

/-- Global TOU minimum attainment for `IsWithoutETFeasible S`. -/
theorem exists_isMinOn_withoutET_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsWithoutETFeasible S X}.Nonempty) :
    ∃ X, IsWithoutETFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsWithoutETFeasible S X} X :=
  (isCompact_withoutETFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsWithoutETFeasible S`. -/
theorem exists_isMinOn_withoutET_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsWithoutETFeasible S X}.Nonempty) :
    ∃ X, IsWithoutETFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsWithoutETFeasible S X} X :=
  (isCompact_withoutETFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

/-- Closedness of `{X | IsV2BAloneNetworkFeasible S X}` under physical parameters. -/
theorem isClosed_v2bAloneNetworkFeasible {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) :
    IsClosed {X : StackingVars I N H | IsV2BAloneNetworkFeasible S X} := by
  have heq : {X : StackingVars I N H | IsV2BAloneNetworkFeasible S X} =
      {X | IsVSCoupledFeasible S X} ∩ ({X | X.pV2G = 0} ∩ {X | X.pETs = 0} ∩ {X | X.pETb = 0} ∩
        {X | ∀ i : Fin I, ∀ t : Fin H, max (X.comm.pEVEx i t) 0 = X.pV2B i t}) := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isV2BAloneNetworkFeasible_iff, and_assoc]
    refine ⟨fun ⟨hvs, hv2g, hets, hetb, hpos⟩ ↦ ⟨hvs, hv2g, hets, hetb, fun i t ↦ ?_⟩,
      fun ⟨hvs, hv2g, hets, hetb, hmax⟩ ↦ ⟨hvs, hv2g, hets, hetb, fun i t hp ↦ ?_⟩⟩
    · rcases lt_or_ge 0 (X.comm.pEVEx i t) with hp | hle
      · rw [max_eq_left hp.le]; exact hpos i t hp
      · rw [max_eq_right hle, (hvs.2.pV2B_eq_zero_of_nonpos hle).symm]
    · simpa [max_eq_left hp.le] using hmax i t
  rw [heq]; exact (isClosed_vsCoupledFeasible hS).inter ((((isClosed_eq continuous_pV2G
    continuous_const).inter (isClosed_eq continuous_pETs continuous_const)).inter
    (isClosed_eq continuous_pETb continuous_const)).inter (isClosed_forall₂ _ fun i t ↦
      isClosed_eq ((continuous_apply t |>.comp (continuous_apply i |>.comp
        continuous_pEVEx)).max continuous_const) (by fun_prop)))

/-- Compactness of `{X | IsV2BAloneNetworkFeasible S X}` under physical parameters. -/
theorem isCompact_v2bAloneNetworkFeasible {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsV2BAloneNetworkFeasible S X} :=
  (isCompact_vsCoupledFeasible hS).of_isClosed_subset (isClosed_v2bAloneNetworkFeasible hS)
    fun _ h ↦ h.1

/-- Global TOU minimum attainment for `IsV2BAloneNetworkFeasible S`. -/
theorem exists_isMinOn_v2bAloneNetwork_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsV2BAloneNetworkFeasible S X}.Nonempty) :
    ∃ X, IsV2BAloneNetworkFeasible S X ∧
      IsMinOn (horizonCostTOU S) {X | IsV2BAloneNetworkFeasible S X} X :=
  (isCompact_v2bAloneNetworkFeasible hS).exists_isMinOn hne
    (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsV2BAloneNetworkFeasible S`. -/
theorem exists_isMinOn_v2bAloneNetwork_horizonCostTPT [Nonempty (Fin H)]
    {S : StackingParams I N H} (hS : IsPhysicalStackingParams S)
    (hne : {X | IsV2BAloneNetworkFeasible S X}.Nonempty) : ∃ X, IsV2BAloneNetworkFeasible S X ∧
      IsMinOn (horizonCostTPT S) {X | IsV2BAloneNetworkFeasible S X} X :=
  (isCompact_v2bAloneNetworkFeasible hS).exists_isMinOn hne
    (continuous_horizonCostTPT S).continuousOn

/-- Closedness of `{X | IsV2GAloneFeasible S X}` for every parameter vector `S`. -/
theorem isClosed_v2gAloneFeasible (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsV2GAloneFeasible S X} := by
  have heq : {X : StackingVars I N H | IsV2GAloneFeasible S X} =
      {X | IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
          IsSubstationAnchored S.feeder X.feeder} ∩
        ({X | X.pV2B = 0} ∩ {X | X.pETs = 0} ∩ {X | X.pETb = 0} ∩ {X | X.yBin = 0} ∩
          {X | ∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i} ∩
          {X | ∀ i t, X.pV2G i t = max (X.comm.pEVEx i t) 0 ∧ X.comm.pGrid i t =
            (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) -
              min (X.comm.pEVEx i t) 0}) := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isV2GAloneFeasible_iff,
      if_pos_export_eq_iff, and_assoc]
  rw [heq]; exact (isClosed_communityFeederAnchored S).inter (((((isClosed_eq continuous_pV2B
    continuous_const).inter (isClosed_eq continuous_pETs continuous_const)).inter
    (isClosed_eq continuous_pETb continuous_const)).inter (isClosed_eq continuous_yBin
    continuous_const)).inter (isClosed_forall₂ _ fun i t ↦ isClosed_Icc_map (by fun_prop)
    continuous_const continuous_const) |>.inter (isClosed_exportSplit (fun i t ↦ by fun_prop)
    (fun i t ↦ by fun_prop) S))

/-- Compactness of `{X | IsV2GAloneFeasible S X}` under physical parameters. -/
theorem isCompact_v2gAloneFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsV2GAloneFeasible S X} := by
  refine isCompact_of_feasible_sub hS (isClosed_v2gAloneFeasible S) fun X hX ↦ ?_
  have h0 : (0 : ℝ) ≤ evalRadius S := zero_le_one.trans (evalRadius_parts hS).1
  refine ⟨hX.1, hX.2.1, fun i t ↦ by rw [hX.2.2.2.1]; simpa using h0,
    fun i t ↦ abs_le_of_nonneg_le_eval (hX.2.2.2.2.2.2.2.1 i t)
      (evalComm_parts_le_evalRadius hS i).2.2.2.2.1,
    fun i t ↦ by rw [hX.2.2.2.2.1]; simpa using h0,
    fun i t ↦ by rw [hX.2.2.2.2.2.1]; simpa using h0,
    fun i t ↦ by rw [hX.2.2.2.2.2.2.1]; simpa using h0⟩

/-- Global TOU minimum attainment for `IsV2GAloneFeasible S`. -/
theorem exists_isMinOn_v2gAlone_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsV2GAloneFeasible S X}.Nonempty) :
    ∃ X, IsV2GAloneFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsV2GAloneFeasible S X} X :=
  (isCompact_v2gAloneFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsV2GAloneFeasible S`. -/
theorem exists_isMinOn_v2gAlone_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsV2GAloneFeasible S X}.Nonempty) :
    ∃ X, IsV2GAloneFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsV2GAloneFeasible S X} X :=
  (isCompact_v2gAloneFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

/-- Closedness of `{X | IsETAloneFeasible S X}` for every parameter vector `S`. -/
theorem isClosed_etAloneFeasible (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsETAloneFeasible S X} := by
  have heq : {X : StackingVars I N H | IsETAloneFeasible S X} =
      {X | IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
          IsSubstationAnchored S.feeder X.feeder} ∩
        ({X | X.pV2B = 0} ∩ {X | X.pV2G = 0} ∩ {X | X.yBin = 0} ∩
          {X | ∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i} ∩
          {X | ∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i} ∩
          {X | ∀ t, etMarketBalance X t} ∩
          {X | ∀ i t, X.pETs i t * X.pETb i t = 0} ∩
          {X | ∀ i t, X.pETs i t = max (X.comm.pEVEx i t) 0 ∧ X.comm.pGrid i t + X.pETb i t =
            (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) -
              min (X.comm.pEVEx i t) 0}) := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isETAloneFeasible_iff,
      if_pos_export_eq_iff, and_assoc]
  rw [heq]; exact (isClosed_communityFeederAnchored S).inter (((((((isClosed_eq continuous_pV2B
    continuous_const).inter (isClosed_eq continuous_pV2G continuous_const)).inter
    (isClosed_eq continuous_yBin continuous_const)).inter (isClosed_forall₂ _ fun i t ↦
    isClosed_Icc_map (by fun_prop) continuous_const continuous_const)).inter (isClosed_forall₂ _
    fun i t ↦ isClosed_Icc_map (by fun_prop) continuous_const continuous_const)).inter
    isClosed_etMarketBalance_eval).inter (isClosed_forall₂ _ fun i t ↦
    isClosed_eq (by fun_prop) continuous_const) |>.inter (isClosed_exportSplit
    (fun i t ↦ by fun_prop) (fun i t ↦ by fun_prop) S))

/-- Compactness of `{X | IsETAloneFeasible S X}` under physical parameters. -/
theorem isCompact_etAloneFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsETAloneFeasible S X} := by
  refine isCompact_of_feasible_sub hS (isClosed_etAloneFeasible S) fun X hX ↦ ?_
  have h0 : (0 : ℝ) ≤ evalRadius S := zero_le_one.trans (evalRadius_parts hS).1
  refine ⟨hX.1, hX.2.1, fun i t ↦ by rw [hX.2.2.2.1]; simpa using h0,
    fun i t ↦ by rw [hX.2.2.2.2.1]; simpa using h0,
    fun i t ↦ abs_le_of_nonneg_le_eval (hX.2.2.2.2.2.2.1 i t)
      (evalComm_parts_le_evalRadius hS i).2.2.2.2.2.1,
    fun i t ↦ abs_le_of_nonneg_le_eval (hX.2.2.2.2.2.2.2.1 i t)
      (evalComm_parts_le_evalRadius hS i).2.2.2.2.2.2,
    fun i t ↦ by rw [hX.2.2.2.2.2.1]; simpa using h0⟩

/-- Global TOU minimum attainment for `IsETAloneFeasible S`. -/
theorem exists_isMinOn_etAlone_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsETAloneFeasible S X}.Nonempty) :
    ∃ X, IsETAloneFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsETAloneFeasible S X} X :=
  (isCompact_etAloneFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsETAloneFeasible S`. -/
theorem exists_isMinOn_etAlone_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsETAloneFeasible S X}.Nonempty) :
    ∃ X, IsETAloneFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsETAloneFeasible S X} X :=
  (isCompact_etAloneFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

/-- Closedness of `{X | IsWithoutV2BFeasible S X}` for every parameter vector `S`. -/
theorem isClosed_withoutV2BFeasible (S : StackingParams I N H) :
    IsClosed {X : StackingVars I N H | IsWithoutV2BFeasible S X} := by
  have heq : {X : StackingVars I N H | IsWithoutV2BFeasible S X} =
      {X | IsCommunityFeasible S.comm X.comm ∧ IsDistFlowFeeder S.feeder X.feeder X.comm.pRcEx ∧
          IsSubstationAnchored S.feeder X.feeder} ∩
        ({X | X.pV2B = 0} ∩ {X | X.yBin = 0} ∩
          {X | ∀ i t, 0 ≤ X.pV2G i t ∧ X.pV2G i t ≤ S.maxV2G i} ∩
          {X | ∀ i t, 0 ≤ X.pETs i t ∧ X.pETs i t ≤ S.maxETs i} ∩
          {X | ∀ i t, 0 ≤ X.pETb i t ∧ X.pETb i t ≤ S.maxETb i} ∩
          {X | ∀ t, etMarketBalance X t} ∩
          {X | ∀ i t, (X.pV2G i t + X.pETs i t) * X.pETb i t = 0} ∩
          {X | ∀ i t, X.pV2G i t + X.pETs i t = max (X.comm.pEVEx i t) 0 ∧
            X.comm.pGrid i t + X.pETb i t =
              (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) -
                min (X.comm.pEVEx i t) 0}) := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isWithoutV2BFeasible_iff,
      if_pos_export_eq_iff, and_assoc]
  rw [heq]; exact (isClosed_communityFeederAnchored S).inter (((((((isClosed_eq continuous_pV2B
    continuous_const).inter (isClosed_eq continuous_yBin continuous_const)).inter
    (isClosed_forall₂ _ fun i t ↦ isClosed_Icc_map (by fun_prop) continuous_const
      continuous_const)).inter (isClosed_forall₂ _ fun i t ↦ isClosed_Icc_map (by fun_prop)
      continuous_const continuous_const)).inter (isClosed_forall₂ _ fun i t ↦ isClosed_Icc_map
      (by fun_prop) continuous_const continuous_const)).inter isClosed_etMarketBalance_eval).inter
    (isClosed_forall₂ _ fun i t ↦ isClosed_eq (by fun_prop) continuous_const) |>.inter
    (isClosed_exportSplit (fun i t ↦ by fun_prop) (fun i t ↦ by fun_prop) S))

/-- Compactness of `{X | IsWithoutV2BFeasible S X}` under physical parameters. -/
theorem isCompact_withoutV2BFeasible {S : StackingParams I N H} (hS : IsPhysicalStackingParams S) :
    IsCompact {X : StackingVars I N H | IsWithoutV2BFeasible S X} := by
  refine isCompact_of_feasible_sub hS (isClosed_withoutV2BFeasible S) fun X hX ↦ ?_
  have h0 : (0 : ℝ) ≤ evalRadius S := zero_le_one.trans (evalRadius_parts hS).1
  refine ⟨hX.1, hX.2.1, fun i t ↦ by rw [hX.2.2.2.1]; simpa using h0,
    fun i t ↦ abs_le_of_nonneg_le_eval (hX.2.2.2.2.2.1 i t)
      (evalComm_parts_le_evalRadius hS i).2.2.2.2.1,
    fun i t ↦ abs_le_of_nonneg_le_eval (hX.2.2.2.2.2.2.1 i t)
      (evalComm_parts_le_evalRadius hS i).2.2.2.2.2.1,
    fun i t ↦ abs_le_of_nonneg_le_eval (hX.2.2.2.2.2.2.2.1 i t)
      (evalComm_parts_le_evalRadius hS i).2.2.2.2.2.2,
    fun i t ↦ by rw [hX.2.2.2.2.1]; simpa using h0⟩

/-- Global TOU minimum attainment for `IsWithoutV2BFeasible S`. -/
theorem exists_isMinOn_withoutV2B_horizonCostTOU {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsWithoutV2BFeasible S X}.Nonempty) :
    ∃ X, IsWithoutV2BFeasible S X ∧ IsMinOn (horizonCostTOU S) {X | IsWithoutV2BFeasible S X} X :=
  (isCompact_withoutV2BFeasible hS).exists_isMinOn hne (continuous_horizonCostTOU S).continuousOn

/-- Global TPT minimum attainment for `IsWithoutV2BFeasible S`. -/
theorem exists_isMinOn_withoutV2B_horizonCostTPT [Nonempty (Fin H)] {S : StackingParams I N H}
    (hS : IsPhysicalStackingParams S) (hne : {X | IsWithoutV2BFeasible S X}.Nonempty) :
    ∃ X, IsWithoutV2BFeasible S X ∧ IsMinOn (horizonCostTPT S) {X | IsWithoutV2BFeasible S X} X :=
  (isCompact_withoutV2BFeasible hS).exists_isMinOn hne (continuous_horizonCostTPT S).continuousOn

end Baselines

/-! ### Value-stacking synergy, V2B dominance, and strict separation witnesses -/

section SynergyAndDominance

variable {I N H : ℕ}

private lemma horizonCostTOU_with_yBin_zero (S : StackingParams I N H) (X : StackingVars I N H) :
    horizonCostTOU S { X with yBin := 0 } = horizonCostTOU S X := by
  simp only [horizonCostTOU_apply, slotCostTOU_apply, gridCostAtTOU_apply,
    batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply]

private lemma horizonCostTPT_with_yBin_zero [Nonempty (Fin H)] (S : StackingParams I N H)
    (X : StackingVars I N H) : horizonCostTPT S { X with yBin := 0 } = horizonCostTPT S X := by
  simp only [horizonCostTPT_apply, totalGridCostTPT_apply, batteryDegradationCostAt_apply,
    discomfortCostAt_apply, v2gRevenueAt_apply]

/-- Every `ChargeOnly` feasible trajectory is feasible for coupled value stacking. -/
theorem IsChargeOnlyFeasible.vsCoupled {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) : IsVSCoupledFeasible S X := h.1
/-- Every `WithoutV2G` feasible trajectory is feasible for coupled value stacking. -/
theorem IsWithoutV2GFeasible.vsCoupled {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsWithoutV2GFeasible S X) : IsVSCoupledFeasible S X := h.1
/-- Every `WithoutET` feasible trajectory is feasible for coupled value stacking. -/
theorem IsWithoutETFeasible.vsCoupled {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsWithoutETFeasible S X) : IsVSCoupledFeasible S X := h.1
/-- Every `V2BAloneNetwork` feasible trajectory is feasible for coupled value stacking. -/
theorem IsV2BAloneNetworkFeasible.vsCoupled {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsV2BAloneNetworkFeasible S X) : IsVSCoupledFeasible S X := h.1
/-- Every `V2BAloneNetwork` feasible trajectory satisfies `IsWithoutV2GFeasible`. -/
theorem IsV2BAloneNetworkFeasible.withoutV2G {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsV2BAloneNetworkFeasible S X) : IsWithoutV2GFeasible S X := ⟨h.1, h.2.1⟩
/-- Every `V2BAloneNetwork` feasible trajectory satisfies `IsWithoutETFeasible`. -/
theorem IsV2BAloneNetworkFeasible.withoutET {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsV2BAloneNetworkFeasible S X) : IsWithoutETFeasible S X := ⟨h.1, h.2.2.1, h.2.2.2.1⟩
/-- Every `V2BAloneNetwork` feasible trajectory satisfies unnetworked `IsV2BAloneFeasible`. -/
theorem IsV2BAloneNetworkFeasible.v2bAlone {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsV2BAloneNetworkFeasible S X) : IsV2BAloneFeasible S X := by
  refine ⟨h.1.1.community, fun i t ↦ h.1.1.v2b_bounds i t, h.2.1, h.2.2.1, h.2.2.2.1,
    h.1.2, h.2.2.2.2, fun i t ↦ ?_⟩
  have hrc := rcEx_nonpos_of_v2b_abs h.1.1.community h.1.2 h.2.2.2.2 i t
  have himp := ((h.1.1.conditional_balance i t).2 hrc).2
  have hetb : X.pETb i t = 0 := by rw [h.2.2.2.1]; rfl
  linarith

private lemma evEx_nonpos_of_chargeOnly {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) (i : Fin I) (t : Fin H) : X.comm.pEVEx i t ≤ 0 := by
  rw [h.1.1.community.ev_export_eq i t]; refine Finset.sum_nonpos fun u _ ↦ ?_
  have hd : X.comm.pEVd u t = 0 := by rw [h.2.1]; rfl
  linarith [(h.1.1.community.ev_charge_bounds u t).1]

/-- Every `ChargeOnly` feasible trajectory satisfies `IsV2BAloneNetworkFeasible`. -/
theorem IsChargeOnlyFeasible.v2bAloneNetwork {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) : IsV2BAloneNetworkFeasible S X :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, fun i t hp ↦
    absurd hp (not_lt.mpr (evEx_nonpos_of_chargeOnly h i t))⟩

private lemma chargeOnly_export_split {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) (i : Fin I) (t : Fin H) : ¬ 0 < X.comm.pEVEx i t ∧
      X.comm.pGrid i t + X.pETb i t =
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.comm.pEVEx i t := by
  have hev := evEx_nonpos_of_chargeOnly h i t
  have hrc : X.comm.pRcEx i t ≤ 0 := by
    have := h.1.1.community.rc_export_eq i t; have := h.1.1.community.pv_balance i t; linarith
  have himp := ((h.1.1.conditional_balance i t).2 hrc).2
  have hrc_eq := h.1.1.community.rc_export_eq i t
  exact ⟨not_lt.mpr hev, by linarith⟩

/-- Zeroing `yBin` embeds every `ChargeOnly` feasible trajectory into `IsV2GAloneFeasible`. -/
theorem IsChargeOnlyFeasible.v2gAlone_zeroYBin {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) : IsV2GAloneFeasible S { X with yBin := 0 } := by
  refine ⟨h.1.1.community, h.1.1.feeder, h.1.1.substationAnchored, h.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2, rfl, fun i t ↦ by simpa [h.2.2.2.1] using h.1.1.v2g_bounds i t, fun i t ↦ ?_⟩
  obtain ⟨hne, heq⟩ := chargeOnly_export_split h i t
  have hetb : X.pETb i t = 0 := by rw [h.2.2.2.2.2]; rfl
  have hv2g : X.pV2G i t = 0 := by rw [h.2.2.2.1]; rfl
  simp only [hne, ↓reduceIte]; exact ⟨hv2g, by linarith⟩

/-- Zeroing `yBin` embeds every `ChargeOnly` feasible trajectory into `IsETAloneFeasible`. -/
theorem IsChargeOnlyFeasible.etAlone_zeroYBin {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) : IsETAloneFeasible S { X with yBin := 0 } := by
  refine ⟨h.1.1.community, h.1.1.feeder, h.1.1.substationAnchored, h.2.2.1, h.2.2.2.1, rfl,
    fun i t ↦ by simpa [h.2.2.2.2.1] using h.1.1.ets_bounds i t,
    fun i t ↦ by simpa [h.2.2.2.2.2] using h.1.1.etb_bounds i t,
    fun t ↦ by simpa [etMarketBalance_iff] using h.1.1.et_balance t,
    fun i t ↦ by simp [h.2.2.2.2.1], fun i t ↦ ?_⟩
  obtain ⟨hne, heq⟩ := chargeOnly_export_split h i t
  have hets : X.pETs i t = 0 := by rw [h.2.2.2.2.1]; rfl
  simp only [hne, ↓reduceIte]; exact ⟨hets, heq⟩

/-- Every `V2GAlone` trajectory satisfies `IsWithoutV2BFeasible` (`S.maxETs, S.maxETb ≥ 0`). -/
theorem IsV2GAloneFeasible.withoutV2B {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (h : IsV2GAloneFeasible S X) : IsWithoutV2BFeasible S X := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    fun i t ↦ ⟨by simp [h.2.2.2.2.1], by simpa [h.2.2.2.2.1] using hS.maxETs_nonneg i⟩,
    fun i t ↦ ⟨by simp [h.2.2.2.2.2.1], by simpa [h.2.2.2.2.2.1] using hS.maxETb_nonneg i⟩,
    fun t ↦ by simp [etMarketBalance_iff, h.2.2.2.2.1, h.2.2.2.2.2.1],
    fun i t ↦ by simp [h.2.2.2.2.2.1], fun i t ↦ ?_⟩
  have hsp := h.2.2.2.2.2.2.2.2 i t
  have hets : X.pETs i t = 0 := by rw [h.2.2.2.2.1]; rfl
  have hetb : X.pETb i t = 0 := by rw [h.2.2.2.2.2.1]; rfl
  split_ifs at hsp ⊢ <;> exact ⟨by linarith [hsp.1], by linarith [hsp.2]⟩

/-- Every `ETAlone` trajectory satisfies `IsWithoutV2BFeasible` (`S.maxV2G ≥ 0`). -/
theorem IsETAloneFeasible.withoutV2B {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (h : IsETAloneFeasible S X) : IsWithoutV2BFeasible S X := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
    fun i t ↦ ⟨by simp [h.2.2.2.2.1], by simpa [h.2.2.2.2.1] using hS.maxV2G_nonneg i⟩,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun i t ↦ by simpa [h.2.2.2.2.1] using h.2.2.2.2.2.2.2.2.2.1 i t, fun i t ↦ ?_⟩
  have hsp := h.2.2.2.2.2.2.2.2.2.2 i t; have hv2g : X.pV2G i t = 0 := by rw [h.2.2.2.2.1]; rfl
  split_ifs at hsp ⊢ <;> exact ⟨by linarith [hsp.1], hsp.2⟩

/-- Zeroing `yBin` embeds every `ChargeOnly` feasible trajectory into `IsWithoutV2BFeasible`. -/
theorem IsChargeOnlyFeasible.withoutV2B_zeroYBin {S : StackingParams I N H} {X : StackingVars I N H}
    (h : IsChargeOnlyFeasible S X) : IsWithoutV2BFeasible S { X with yBin := 0 } := by
  refine ⟨h.1.1.community, h.1.1.feeder, h.1.1.substationAnchored, h.2.2.1, rfl,
    fun i t ↦ by simpa [h.2.2.2.1] using h.1.1.v2g_bounds i t,
    fun i t ↦ by simpa [h.2.2.2.2.1] using h.1.1.ets_bounds i t,
    fun i t ↦ by simpa [h.2.2.2.2.2] using h.1.1.etb_bounds i t,
    fun t ↦ by simpa [etMarketBalance_iff] using h.1.1.et_balance t,
    fun i t ↦ by simp [h.2.2.2.2.2], fun i t ↦ ?_⟩
  obtain ⟨hne, heq⟩ := chargeOnly_export_split h i t
  have hv2g : X.pV2G i t = 0 := by rw [h.2.2.2.1]; rfl
  have hets : X.pETs i t = 0 := by rw [h.2.2.2.2.1]; rfl
  simp only [hne, ↓reduceIte]; exact ⟨by linarith, heq⟩

/-- Minimum TOU cost dominance of coupled value stacking over `ChargeOnly`. -/
theorem isMinOn_coupled_le_of_chargeOnly_TOU {S : StackingParams I N H} {X₁ X₂ : StackingVars I N H}
    (h1 : IsMinOn (horizonCostTOU S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ := h1 h2.vsCoupled
/-- Minimum TPT cost dominance of coupled value stacking over `ChargeOnly`. -/
theorem isMinOn_coupled_le_of_chargeOnly_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ := h1 h2.vsCoupled
/-- Minimum TOU cost dominance of coupled value stacking over `WithoutV2G`. -/
theorem isMinOn_coupled_le_of_withoutV2G_TOU {S : StackingParams I N H} {X₁ X₂ : StackingVars I N H}
    (h1 : IsMinOn (horizonCostTOU S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsWithoutV2GFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ := h1 h2.vsCoupled
/-- Minimum TPT cost dominance of coupled value stacking over `WithoutV2G`. -/
theorem isMinOn_coupled_le_of_withoutV2G_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsWithoutV2GFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ := h1 h2.vsCoupled
/-- Minimum TOU cost dominance of coupled value stacking over `WithoutET`. -/
theorem isMinOn_coupled_le_of_withoutET_TOU {S : StackingParams I N H} {X₁ X₂ : StackingVars I N H}
    (h1 : IsMinOn (horizonCostTOU S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsWithoutETFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ := h1 h2.vsCoupled
/-- Minimum TPT cost dominance of coupled value stacking over `WithoutET`. -/
theorem isMinOn_coupled_le_of_withoutET_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsWithoutETFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ := h1 h2.vsCoupled
/-- Minimum TOU cost dominance of coupled value stacking over `V2BAloneNetwork`. -/
theorem isMinOn_coupled_le_of_v2bAloneNetwork_TOU {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTOU S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsV2BAloneNetworkFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ :=
  h1 h2.vsCoupled
/-- Minimum TPT cost dominance of coupled value stacking over `V2BAloneNetwork`. -/
theorem isMinOn_coupled_le_of_v2bAloneNetwork_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsVSCoupledFeasible S X} X₁)
    (h2 : IsV2BAloneNetworkFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ :=
  h1 h2.vsCoupled
/-- Minimum TOU cost of `V2GAlone` never exceeds `ChargeOnly`. -/
theorem isMinOn_v2gAlone_le_of_chargeOnly_TOU {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTOU S) {X | IsV2GAloneFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ :=
  (h1 h2.v2gAlone_zeroYBin).trans (horizonCostTOU_with_yBin_zero S X₂).le
/-- Minimum TPT cost of `V2GAlone` never exceeds `ChargeOnly`. -/
theorem isMinOn_v2gAlone_le_of_chargeOnly_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsV2GAloneFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ :=
  (h1 h2.v2gAlone_zeroYBin).trans (horizonCostTPT_with_yBin_zero S X₂).le
/-- Minimum TOU cost of `ETAlone` never exceeds `ChargeOnly`. -/
theorem isMinOn_etAlone_le_of_chargeOnly_TOU {S : StackingParams I N H} {X₁ X₂ : StackingVars I N H}
    (h1 : IsMinOn (horizonCostTOU S) {X | IsETAloneFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ :=
  (h1 h2.etAlone_zeroYBin).trans (horizonCostTOU_with_yBin_zero S X₂).le
/-- Minimum TPT cost of `ETAlone` never exceeds `ChargeOnly`. -/
theorem isMinOn_etAlone_le_of_chargeOnly_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsETAloneFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ :=
  (h1 h2.etAlone_zeroYBin).trans (horizonCostTPT_with_yBin_zero S X₂).le
/-- Minimum TOU cost of `WithoutV2B` never exceeds `V2GAlone`. -/
theorem isMinOn_withoutV2B_le_of_v2gAlone_TOU {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (hS : IsPhysicalStackingParams S)
    (h1 : IsMinOn (horizonCostTOU S) {X | IsWithoutV2BFeasible S X} X₁)
    (h2 : IsV2GAloneFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ :=
  h1 (h2.withoutV2B hS)
/-- Minimum TPT cost of `WithoutV2B` never exceeds `V2GAlone`. -/
theorem isMinOn_withoutV2B_le_of_v2gAlone_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (hS : IsPhysicalStackingParams S)
    (h1 : IsMinOn (horizonCostTPT S) {X | IsWithoutV2BFeasible S X} X₁)
    (h2 : IsV2GAloneFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ :=
  h1 (h2.withoutV2B hS)
/-- Minimum TOU cost of `WithoutV2B` never exceeds `ETAlone`. -/
theorem isMinOn_withoutV2B_le_of_etAlone_TOU {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (hS : IsPhysicalStackingParams S)
    (h1 : IsMinOn (horizonCostTOU S) {X | IsWithoutV2BFeasible S X} X₁)
    (h2 : IsETAloneFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ :=
  h1 (h2.withoutV2B hS)
/-- Minimum TPT cost of `WithoutV2B` never exceeds `ETAlone`. -/
theorem isMinOn_withoutV2B_le_of_etAlone_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (hS : IsPhysicalStackingParams S)
    (h1 : IsMinOn (horizonCostTPT S) {X | IsWithoutV2BFeasible S X} X₁)
    (h2 : IsETAloneFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ :=
  h1 (h2.withoutV2B hS)
/-- Minimum TOU cost of `WithoutV2B` never exceeds `ChargeOnly`. -/
theorem isMinOn_withoutV2B_le_of_chargeOnly_TOU {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTOU S) {X | IsWithoutV2BFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTOU S X₁ ≤ horizonCostTOU S X₂ :=
  (h1 h2.withoutV2B_zeroYBin).trans (horizonCostTOU_with_yBin_zero S X₂).le
/-- Minimum TPT cost of `WithoutV2B` never exceeds `ChargeOnly`. -/
theorem isMinOn_withoutV2B_le_of_chargeOnly_TPT [Nonempty (Fin H)] {S : StackingParams I N H}
    {X₁ X₂ : StackingVars I N H} (h1 : IsMinOn (horizonCostTPT S) {X | IsWithoutV2BFeasible S X} X₁)
    (h2 : IsChargeOnlyFeasible S X₂) : horizonCostTPT S X₁ ≤ horizonCostTPT S X₂ :=
  (h1 h2.withoutV2B_zeroYBin).trans (horizonCostTPT_with_yBin_zero S X₂).le

/-- Canonical V2B-prioritized reallocation constructed from a `V2GAlone` trajectory `X`. -/
noncomputable def v2bShiftFromV2GAlone (S : StackingParams I N H)
    (X : StackingVars I N H) : StackingVars I N H where
  comm := { X.comm with pGrid := fun i t ↦ max (-X.comm.pRcEx i t) 0 }
  feeder := X.feeder; pV2B := v2bPriorityTarget S X
  pV2G := fun i t ↦ max (X.comm.pRcEx i t) 0; pETs := 0; pETb := 0
  yBin := fun i t ↦ @ite ℝ (X.comm.pRcEx i t ≤ 0) (Classical.propDecidable _) 1 0
lemma v2bShiftFromV2GAlone_def (S : StackingParams I N H) (X : StackingVars I N H) :
    v2bShiftFromV2GAlone S X =
      { comm := { X.comm with pGrid := fun i t ↦ max (-X.comm.pRcEx i t) 0 }
        feeder := X.feeder, pV2B := v2bPriorityTarget S X,
        pV2G := fun i t ↦ max (X.comm.pRcEx i t) 0, pETs := 0, pETb := 0,
        yBin := fun i t ↦ @ite ℝ (X.comm.pRcEx i t ≤ 0) (Classical.propDecidable _) 1 0 } := rfl

@[simp, grind =] lemma v2bShiftFromV2GAlone_pGrid (S : StackingParams I N H)
    (X : StackingVars I N H) (i : Fin I) (t : Fin H) :
    (v2bShiftFromV2GAlone S X).comm.pGrid i t = max (-X.comm.pRcEx i t) 0 := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pV2B (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).pV2B = v2bPriorityTarget S X := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pV2G (S : StackingParams I N H)
    (X : StackingVars I N H) (i : Fin I) (t : Fin H) :
    (v2bShiftFromV2GAlone S X).pV2G i t = max (X.comm.pRcEx i t) 0 := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pETs (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).pETs = 0 := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pETb (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).pETb = 0 := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_yBin (S : StackingParams I N H)
    (X : StackingVars I N H) (i : Fin I) (t : Fin H) :
    (v2bShiftFromV2GAlone S X).yBin i t =
      @ite ℝ (X.comm.pRcEx i t ≤ 0) (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pRcEx (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).comm.pRcEx = X.comm.pRcEx := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pEVc (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).comm.pEVc = X.comm.pEVc := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_pEVd (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).comm.pEVd = X.comm.pEVd := rfl
@[simp, grind =] lemma v2bShiftFromV2GAlone_tInB (S : StackingParams I N H)
    (X : StackingVars I N H) : (v2bShiftFromV2GAlone S X).comm.tInB = X.comm.tInB := rfl

private lemma v2gAlone_grid_v2g_sub_eq {S : StackingParams I N H} {X : StackingVars I N H}
    (hX : IsV2GAloneFeasible S X) (i : Fin I) (t : Fin H) :
    let v := min (max (X.comm.pEVEx i t) 0) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
    X.comm.pGrid i t - max (-X.comm.pRcEx i t) 0 = v ∧
    X.pV2G i t - max (X.comm.pRcEx i t) 0 = v ∧ 0 ≤ v := by
  have hpv := hX.1.pv_balance i t; have hrc := hX.1.rc_export_eq i t
  have hsp := hX.2.2.2.2.2.2.2.2 i t
  rcases le_or_gt (X.comm.pEVEx i t) 0 with hle | hp
  · simp only [not_lt.mpr hle, ↓reduceIte] at hsp
    have hrc_le : X.comm.pRcEx i t ≤ 0 := by linarith
    rw [max_eq_right hle, min_eq_left hpv, max_eq_right hrc_le,
      max_eq_left (neg_nonneg.mpr hrc_le), hsp.1, hsp.2]; exact ⟨by linarith, by linarith, le_rfl⟩
  · simp only [hp, ↓reduceIte] at hsp; rw [max_eq_left hp.le]
    rcases le_or_gt (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
      with hdef | hsur
    · have hrc_le : X.comm.pRcEx i t ≤ 0 := by linarith
      rw [min_eq_left hdef, max_eq_right hrc_le, max_eq_left (neg_nonneg.mpr hrc_le), hsp.1, hsp.2]
      exact ⟨by linarith, by linarith, hp.le⟩
    · have hrc_pos : 0 < X.comm.pRcEx i t := by linarith
      rw [min_eq_right hsur.le, max_eq_left hrc_pos.le,
        max_eq_right (neg_nonpos.mpr hrc_pos.le), hsp.1, hsp.2]
      exact ⟨by linarith, by linarith, hpv⟩

private lemma v2gAlone_slot_diff {S : StackingParams I N H} {X : StackingVars I N H}
    (hX : IsV2GAloneFeasible S X) (a : ℝ) (t : Fin H) :
    (∑ i : Fin I, a * X.comm.pGrid i t * S.comm.dt -
      ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt) -
    (∑ i : Fin I, a * max (-X.comm.pRcEx i t) 0 * S.comm.dt -
      ∑ i : Fin I, S.v2gPrice t * max (X.comm.pRcEx i t) 0 * S.comm.dt) =
    ∑ i : Fin I, (a - S.v2gPrice t) * min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) * S.comm.dt := by
  simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hg, hvg, _⟩ := v2gAlone_grid_v2g_sub_eq hX i t
  calc
    _ = a * (X.comm.pGrid i t - max (-X.comm.pRcEx i t) 0) * S.comm.dt -
          S.v2gPrice t * (X.pV2G i t - max (X.comm.pRcEx i t) 0) * S.comm.dt := by ring
    _ = _ := by rw [hg, hvg]; ring

private lemma v2bShiftFromV2GAlone_feasible {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (hX : IsV2GAloneFeasible S X)
    (hcap : ∀ i t, min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) ≤ S.maxV2B i)
    (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM) :
    let X' := v2bShiftFromV2GAlone S X
    IsVSCoupledFeasible S X' ∧ IsWithoutETFeasible S X' ∧
      (∀ i t, X'.pV2B i t = min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) := by
  intro X'; have hC := hX.1
  have hcomm' : IsCommunityFeasible S.comm X'.comm := by
    rw [isCommunityFeasible_iff]
    refine ⟨fun u t hp ↦ hC.ev_soc_step hp, fun u ↦ hC.ev_soc_departure u,
      fun u t ↦ hC.ev_soc_bounds u t, fun u t ↦ hC.ev_charge_bounds u t,
      fun u t ↦ hC.ev_discharge_bounds u t, fun u t ↦ hC.xBin_isBinary u t,
      fun u t hnp ↦ hC.unparked_zero hnp, fun i t ↦ hC.ev_export_eq i t,
      fun i t ↦ hC.hvac_step i t, fun i t ↦ hC.ac_bounds i t, fun i t ↦ hC.temp_bounds i t,
      fun i t ↦ hC.renew_bounds i t, fun i t ↦ ?_, fun i t ↦ hC.pv_balance i t,
      fun i t ↦ hC.rc_export_eq i t⟩
    obtain ⟨hg, _, hv⟩ := v2gAlone_grid_v2g_sub_eq hX i t
    have hgb := (hC.grid_bounds i t).2; rw [v2bShiftFromV2GAlone_pGrid]
    exact ⟨le_max_right _ _, by linarith⟩
  have hbigM : IsBigMV2XBalance S X' := by
    rw [isBigMV2XBalance_iff]; intro i t; have hMi := hM i t
    by_cases hrc : X.comm.pRcEx i t ≤ 0
    · have habs : -X.comm.pRcEx i t ≤ S.bigM := by simpa [abs_of_nonpos hrc] using hMi
      simp only [X', v2bShiftFromV2GAlone_pV2G, v2bShiftFromV2GAlone_pETs,
        v2bShiftFromV2GAlone_pETb, v2bShiftFromV2GAlone_pGrid, v2bShiftFromV2GAlone_pRcEx,
        v2bShiftFromV2GAlone_yBin, Pi.zero_apply, max_eq_right hrc,
        max_eq_left (neg_nonneg.mpr hrc)]; split_ifs
      exact ⟨Optimization.isBinary_one, by linarith, by rw [mul_one]; linarith,
        by linarith, by rw [mul_one]; linarith, by norm_num, by rw [sub_self, mul_zero]; norm_num,
        by linarith, by rw [sub_self, mul_zero]; linarith⟩
    · have hpos : 0 < X.comm.pRcEx i t := lt_of_not_ge hrc
      have habs : X.comm.pRcEx i t ≤ S.bigM := by simpa [abs_of_pos hpos] using hMi
      simp only [X', v2bShiftFromV2GAlone_pV2G, v2bShiftFromV2GAlone_pETs,
        v2bShiftFromV2GAlone_pETb, v2bShiftFromV2GAlone_pGrid, v2bShiftFromV2GAlone_pRcEx,
        v2bShiftFromV2GAlone_yBin, Pi.zero_apply, max_eq_left hpos.le,
        max_eq_right (neg_nonpos.mpr hpos.le)]; split_ifs
      exact ⟨Optimization.isBinary_zero, by linarith, by rw [mul_zero]; linarith,
        by norm_num, by rw [mul_zero]; norm_num, by linarith, by rw [sub_zero, mul_one]; linarith,
        by linarith, by rw [sub_zero, mul_one]; linarith⟩
  have hcoup : IsV2BPriorityCoupled S X' := by
    rw [isV2BPriorityCoupled_iff]; intro i t; rw [v2bShiftFromV2GAlone_pV2B]; rfl
  have hvs : IsVSFeasible S X' := by
    rw [isVSFeasible_iff]
    refine ⟨hcomm', hX.2.1, hX.2.2.1,
      fun i t ↦ hcoup.pV2B_bounds (hS.maxV2B_nonneg i) (hC.pv_balance i t),
      fun i t ↦ ?_, fun i t ↦ ⟨le_rfl, hS.maxETs_nonneg i⟩,
      fun i t ↦ ⟨le_rfl, hS.maxETb_nonneg i⟩, fun t ↦ by simp [etMarketBalance_iff, X'], hbigM⟩
    obtain ⟨_, hvg, hv⟩ := v2gAlone_grid_v2g_sub_eq hX i t
    have hvb := (hX.2.2.2.2.2.2.2.1 i t).2; rw [v2bShiftFromV2GAlone_pV2G]
    exact ⟨le_max_right _ _, by linarith⟩
  refine ⟨⟨hvs, hcoup⟩, ⟨⟨hvs, hcoup⟩, rfl, rfl⟩, fun i t ↦ ?_⟩
  rw [v2bShiftFromV2GAlone_pV2B,
    v2bPriorityTarget_eq_min_max (hS.maxV2B_nonneg i) (hC.pv_balance i t), min_eq_right (hcap i t)]

/-- Behind-the-meter V2B dominance over V2G Alone under TOU pricing (Sections 6.1, 6.5). -/
theorem v2x_dominates_v2gAlone_TOU {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (hX : IsV2GAloneFeasible S X)
    (hcap : ∀ i t, min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) ≤ S.maxV2B i)
    (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM) :
    let X' := v2bShiftFromV2GAlone S X
    IsVSCoupledFeasible S X' ∧ IsWithoutETFeasible S X' ∧
    (∀ i t, X'.pV2B i t = min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) ∧
    (∀ t : Fin H, slotCostTOU S X t - slotCostTOU S X' t =
      ∑ i : Fin I, (S.comm.touPrice t - S.v2gPrice t) * min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) * S.comm.dt) ∧
    ((∀ t : Fin H, S.v2gPrice t ≤ S.comm.touPrice t) →
      (∀ t : Fin H, slotCostTOU S X' t ≤ slotCostTOU S X t) ∧
        horizonCostTOU S X' ≤ horizonCostTOU S X) := by
  intro X'; obtain ⟨hvs, hwet, hpv2b⟩ := v2bShiftFromV2GAlone_feasible hS hX hcap hM
  have hslot : ∀ t : Fin H, slotCostTOU S X t - slotCostTOU S X' t =
      ∑ i : Fin I, (S.comm.touPrice t - S.v2gPrice t) * min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) * S.comm.dt := fun t ↦ by
    simp only [slotCostTOU_apply, gridCostAtTOU_apply, batteryDegradationCostAt_apply,
      discomfortCostAt_apply, v2gRevenueAt_apply, X', v2bShiftFromV2GAlone_pEVc,
      v2bShiftFromV2GAlone_pEVd, v2bShiftFromV2GAlone_tInB, v2bShiftFromV2GAlone_pGrid,
      v2bShiftFromV2GAlone_pV2G]
    linarith [v2gAlone_slot_diff hX (S.comm.touPrice t) t]
  refine ⟨hvs, hwet, hpv2b, hslot, fun hprice ↦ ?_⟩
  have hle : ∀ t : Fin H, slotCostTOU S X' t ≤ slotCostTOU S X t := fun t ↦ by
    have hs := hslot t
    have hnn : 0 ≤ ∑ i : Fin I, (S.comm.touPrice t - S.v2gPrice t) *
        min (max (X.comm.pEVEx i t) 0)
          (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) * S.comm.dt :=
      Finset.sum_nonneg fun i _ ↦ by
        obtain ⟨_, _, hv⟩ := v2gAlone_grid_v2g_sub_eq hX i t
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hprice t)) hv) hS.comm_physical.dt_pos.le
    linarith
  exact ⟨hle, by simp only [horizonCostTOU_apply]; exact Finset.sum_le_sum fun t _ ↦ hle t⟩

/-- Behind-the-meter V2B dominance over V2G Alone under TPT pricing (Sections 6.1, 6.5). -/
theorem v2x_dominates_v2gAlone_TPT [Nonempty (Fin H)]
    {S : StackingParams I N H} {X : StackingVars I N H}
    (hS : IsPhysicalStackingParams S) (hX : IsV2GAloneFeasible S X)
    (hcap : ∀ i t, min (max (X.comm.pEVEx i t) 0)
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) ≤ S.maxV2B i)
    (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM)
    (hprice : ∀ t : Fin H, S.v2gPrice t ≤ S.comm.tptEnergyPrice) :
    let X' := v2bShiftFromV2GAlone S X
    IsVSCoupledFeasible S X' ∧ IsWithoutETFeasible S X' ∧
      (∀ i t, X'.pV2B i t = min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) ∧
      tptPeakDemand X'.comm ≤ tptPeakDemand X.comm ∧
      horizonCostTPT S X' ≤ horizonCostTPT S X := by
  intro X'; obtain ⟨hvs, hwet, hpv2b⟩ := v2bShiftFromV2GAlone_feasible hS hX hcap hM
  have hpeak : tptPeakDemand X'.comm ≤ tptPeakDemand X.comm := by
    rw [tptPeakDemand_apply]
    refine Finset.sup'_le _ _ fun t _ ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (le_tptPeakDemand X.comm t)
    obtain ⟨hg, _, hv⟩ := v2gAlone_grid_v2g_sub_eq hX i t; rw [v2bShiftFromV2GAlone_pGrid]; linarith
  have hcost : horizonCostTPT S X' ≤ horizonCostTPT S X := by
    have hpeak_cost : S.comm.tptPeakPrice * tptPeakDemand X'.comm ≤
        S.comm.tptPeakPrice * tptPeakDemand X.comm :=
      mul_le_mul_of_nonneg_left hpeak hS.comm_physical.tptPeakPrice_nonneg
    have hvol :
        (∑ t : Fin H, S.comm.tptEnergyPrice * ∑ i : Fin I, X'.comm.pGrid i t * S.comm.dt -
          ∑ t : Fin H, ∑ i : Fin I, S.v2gPrice t * X'.pV2G i t * S.comm.dt) ≤
        (∑ t : Fin H, S.comm.tptEnergyPrice * ∑ i : Fin I, X.comm.pGrid i t * S.comm.dt -
          ∑ t : Fin H, ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt) := by
      rw [← sub_nonneg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun t _ ↦ ?_
      simp only [Finset.mul_sum, ← mul_assoc, X', v2bShiftFromV2GAlone_pGrid,
        v2bShiftFromV2GAlone_pV2G]
      rw [v2gAlone_slot_diff hX S.comm.tptEnergyPrice t]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      obtain ⟨_, _, hv⟩ := v2gAlone_grid_v2g_sub_eq hX i t
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hprice t)) hv) hS.comm_physical.dt_pos.le
    simp only [horizonCostTPT_apply, totalGridCostTPT_eq_sum_energy_add_peak, tptEnergyCostAt_apply,
      batteryDegradationCostAt_apply, discomfortCostAt_apply, v2gRevenueAt_apply,
      Finset.sum_sub_distrib, X', v2bShiftFromV2GAlone_pEVc, v2bShiftFromV2GAlone_pEVd,
      v2bShiftFromV2GAlone_tInB] at *
    linarith
  exact ⟨hvs, hwet, hpv2b, hpeak, hcost⟩

end SynergyAndDominance

/-! ### Performance metrics (`eq27`–`eq30`, cost reductions, and marginal contributions) -/

section PerformanceMetrics

/-- Relative extra cost (`eq27`, `REC`, line 536) normalized by total `actualCost`. -/
noncomputable def relativeExtraCost {I H : ℕ} (a p : Fin I → Fin H → ℝ) : ℝ :=
  (∑ t : Fin H, ∑ i : Fin I, |p i t - a i t|) / (∑ t : Fin H, ∑ i : Fin I, a i t)
lemma relativeExtraCost_def {I H : ℕ} (a p : Fin I → Fin H → ℝ) : relativeExtraCost a p =
    (∑ t : Fin H, ∑ i : Fin I, |p i t - a i t|) / (∑ t : Fin H, ∑ i : Fin I, a i t) := rfl
@[simp, grind =] lemma relativeExtraCost_apply {I H : ℕ} (a p : Fin I → Fin H → ℝ) :
    relativeExtraCost a p =
      (∑ t : Fin H, ∑ i : Fin I, |p i t - a i t|) / (∑ t : Fin H, ∑ i : Fin I, a i t) := rfl

/-- Zero relative extra cost when `predCost = actualCost`. -/
theorem relativeExtraCost_self {I H : ℕ} (a : Fin I → Fin H → ℝ) :
    relativeExtraCost a a = 0 := by simp [relativeExtraCost_apply]

/-- Nonnegativity of `relativeExtraCost` when total actual cost is nonnegative. -/
theorem relativeExtraCost_nonneg {I H : ℕ} {a p : Fin I → Fin H → ℝ}
    (ha : 0 ≤ ∑ t : Fin H, ∑ i : Fin I, a i t) : 0 ≤ relativeExtraCost a p :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha

/-- When total actual cost is strictly positive, `relativeExtraCost` vanishes iff `p = a`. -/
theorem relativeExtraCost_eq_zero_iff {I H : ℕ} {a p : Fin I → Fin H → ℝ}
    (hp : 0 < ∑ t : Fin H, ∑ i : Fin I, a i t) : relativeExtraCost a p = 0 ↔ p = a := by
  rw [relativeExtraCost_apply, div_eq_zero_iff, or_iff_left hp.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ ?_, fun h t _ ↦ by subst h; exact Finset.sum_eq_zero fun _ _ ↦ by simp⟩
  ext i t; exact sub_eq_zero.mp (abs_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ abs_nonneg (p j t - a j t)) |>.mp (h t (Finset.mem_univ t)) i (Finset.mem_univ i)))

/-- Positive scale invariance of `relativeExtraCost` (`0 < c`). -/
theorem relativeExtraCost_smul {I H : ℕ} {c : ℝ} (hc : 0 < c) (a p : Fin I → Fin H → ℝ) :
    relativeExtraCost (fun i t ↦ c * a i t) (fun i t ↦ c * p i t) = relativeExtraCost a p := by
  rw [relativeExtraCost_apply, relativeExtraCost_apply]
  have hnum : (∑ t : Fin H, ∑ i : Fin I, |c * p i t - c * a i t|) =
      c * ∑ t : Fin H, ∑ i : Fin I, |p i t - a i t| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos hc]
  have hden : (∑ t : Fin H, ∑ i : Fin I, c * a i t) = c * ∑ t : Fin H, ∑ i : Fin I, a i t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-- Exact equivalence between `100 * relativeExtraCost` and `relativeExcessPercent`. -/
theorem hundred_mul_relativeExtraCost_eq_relativeExcessPercent {I H : ℕ}
    {a p : Fin I → Fin H → ℝ} (hle : ∀ i t, a i t ≤ p i t)
    (hp : 0 < ∑ t : Fin H, ∑ i : Fin I, a i t) : 100 * relativeExtraCost a p =
      relativeExcessPercent (∑ t : Fin H, ∑ i : Fin I, p i t)
        (∑ t : Fin H, ∑ i : Fin I, a i t) := by
  have hnum : (∑ t : Fin H, ∑ i : Fin I, |p i t - a i t|) =
      (∑ t : Fin H, ∑ i : Fin I, p i t) - (∑ t : Fin H, ∑ i : Fin I, a i t) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hle i t))
  rw [relativeExtraCost_apply, relativeExcessPercent_apply, hnum, mul_div_assoc',
    div_left_inj₀ hp.ne']

private lemma uncurry_relativeL2Error_eq_double_sum {I H : ℕ} (actual pred : Fin I → Fin H → ℝ) :
    NumericalAnalysis.relativeL2Error (Function.uncurry actual) (Function.uncurry pred) =
      Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (pred i t - actual i t) ^ 2) /
        Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (actual i t) ^ 2) := by
  rw [NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_def,
    NumericalAnalysis.l2GridNorm_def, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  congr 2; refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Function.uncurry_apply_pair]; ring

private lemma uncurry_relativeL2Error_eq_zero_iff {I H : ℕ}
    {actual pred : Fin I → Fin H → ℝ} (hact : actual ≠ 0) :
    NumericalAnalysis.relativeL2Error (Function.uncurry actual) (Function.uncurry pred) = 0 ↔
      pred = actual := by
  rw [NumericalAnalysis.relativeL2Error_eq_zero_iff (fun h ↦ hact (by
    ext i t; exact congrFun h (i, t)))]
  exact ⟨fun h ↦ by ext i t; exact congrFun h (i, t), fun h ↦ by subst h; rfl⟩

/-- Relative forecasting error for building load (`eq28`, `\mathrm{RE}_{\mathrm{Bd,load}}`). -/
noncomputable def reBdLoad {I H : ℕ} (a p : Fin I → Fin H → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p)
lemma reBdLoad_def {I H : ℕ} (a p : Fin I → Fin H → ℝ) : reBdLoad a p =
    NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p) := rfl
@[simp, grind =] lemma reBdLoad_apply {I H : ℕ} (a p : Fin I → Fin H → ℝ) : reBdLoad a p =
    NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p) := rfl
/-- Double-sum square-root representation matching `eq28`. -/
theorem reBdLoad_eq_double_sum {I H : ℕ} (a p : Fin I → Fin H → ℝ) : reBdLoad a p =
    Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (p i t - a i t) ^ 2) /
      Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (a i t) ^ 2) :=
  uncurry_relativeL2Error_eq_double_sum a p
/-- Nonnegativity of `reBdLoad`. -/
theorem reBdLoad_nonneg {I H : ℕ} (a p : Fin I → Fin H → ℝ) : 0 ≤ reBdLoad a p :=
  NumericalAnalysis.relativeL2Error_nonneg _ _
/-- Definiteness of `reBdLoad` on a nonzero reference load profile. -/
theorem reBdLoad_eq_zero_iff {I H : ℕ} {a p : Fin I → Fin H → ℝ} (ha : a ≠ 0) :
    reBdLoad a p = 0 ↔ p = a := uncurry_relativeL2Error_eq_zero_iff ha
/-- Nonzero scalar invariance of `reBdLoad`. -/
theorem reBdLoad_const_mul {I H : ℕ} {c : ℝ} (hc : c ≠ 0) (a p : Fin I → Fin H → ℝ) :
    reBdLoad (fun i t ↦ c * a i t) (fun i t ↦ c * p i t) = reBdLoad a p :=
  NumericalAnalysis.relativeL2Error_const_mul hc _ _
/-- RMSE-ratio characterization of `reBdLoad`. -/
theorem reBdLoad_eq_rmse_div {I H : ℕ} [Nonempty (Fin I)] [Nonempty (Fin H)]
    (a p : Fin I → Fin H → ℝ) : reBdLoad a p =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry p) (Function.uncurry a) /
        NumericalAnalysis.rootMeanSquareError (Function.uncurry a) 0 :=
  NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div _ _

/-- Relative forecasting error for solar PV (`eq29`, `\mathrm{RE}_{\mathrm{PV}}`). -/
noncomputable def rePV {I H : ℕ} (a p : Fin I → Fin H → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p)
lemma rePV_def {I H : ℕ} (a p : Fin I → Fin H → ℝ) :
    rePV a p = NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p) := rfl
@[simp, grind =] lemma rePV_apply {I H : ℕ} (a p : Fin I → Fin H → ℝ) :
    rePV a p = NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p) := rfl
/-- Double-sum square-root representation matching `eq29`. -/
theorem rePV_eq_double_sum {I H : ℕ} (a p : Fin I → Fin H → ℝ) : rePV a p =
    Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (p i t - a i t) ^ 2) /
      Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (a i t) ^ 2) :=
  uncurry_relativeL2Error_eq_double_sum a p
/-- Nonnegativity of `rePV`. -/
theorem rePV_nonneg {I H : ℕ} (a p : Fin I → Fin H → ℝ) : 0 ≤ rePV a p :=
  NumericalAnalysis.relativeL2Error_nonneg _ _
/-- Definiteness of `rePV` on a nonzero reference PV profile. -/
theorem rePV_eq_zero_iff {I H : ℕ} {a p : Fin I → Fin H → ℝ} (ha : a ≠ 0) :
    rePV a p = 0 ↔ p = a := uncurry_relativeL2Error_eq_zero_iff ha
/-- Nonzero scalar invariance of `rePV`. -/
theorem rePV_const_mul {I H : ℕ} {c : ℝ} (hc : c ≠ 0) (a p : Fin I → Fin H → ℝ) :
    rePV (fun i t ↦ c * a i t) (fun i t ↦ c * p i t) = rePV a p :=
  NumericalAnalysis.relativeL2Error_const_mul hc _ _
/-- RMSE-ratio characterization of `rePV`. -/
theorem rePV_eq_rmse_div {I H : ℕ} [Nonempty (Fin I)] [Nonempty (Fin H)]
    (a p : Fin I → Fin H → ℝ) : rePV a p =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry p) (Function.uncurry a) /
        NumericalAnalysis.rootMeanSquareError (Function.uncurry a) 0 :=
  NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div _ _

/-- Relative forecasting error for EV arrivals (`eq30`, `\mathrm{RE}_{\mathrm{EV}}`). -/
noncomputable def reEV {I H : ℕ} (a p : Fin I → Fin H → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p)
lemma reEV_def {I H : ℕ} (a p : Fin I → Fin H → ℝ) :
    reEV a p = NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p) := rfl
@[simp, grind =] lemma reEV_apply {I H : ℕ} (a p : Fin I → Fin H → ℝ) :
    reEV a p = NumericalAnalysis.relativeL2Error (Function.uncurry a) (Function.uncurry p) := rfl
/-- Double-sum square-root representation matching `eq30`. -/
theorem reEV_eq_double_sum {I H : ℕ} (a p : Fin I → Fin H → ℝ) : reEV a p =
    Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (p i t - a i t) ^ 2) /
      Real.sqrt (∑ t : Fin H, ∑ i : Fin I, (a i t) ^ 2) :=
  uncurry_relativeL2Error_eq_double_sum a p
/-- Nonnegativity of `reEV`. -/
theorem reEV_nonneg {I H : ℕ} (a p : Fin I → Fin H → ℝ) : 0 ≤ reEV a p :=
  NumericalAnalysis.relativeL2Error_nonneg _ _
/-- Definiteness of `reEV` on a nonzero reference EV arrival profile. -/
theorem reEV_eq_zero_iff {I H : ℕ} {a p : Fin I → Fin H → ℝ} (ha : a ≠ 0) :
    reEV a p = 0 ↔ p = a := uncurry_relativeL2Error_eq_zero_iff ha
/-- Nonzero scalar invariance of `reEV`. -/
theorem reEV_const_mul {I H : ℕ} {c : ℝ} (hc : c ≠ 0) (a p : Fin I → Fin H → ℝ) :
    reEV (fun i t ↦ c * a i t) (fun i t ↦ c * p i t) = reEV a p :=
  NumericalAnalysis.relativeL2Error_const_mul hc _ _
/-- RMSE-ratio characterization of `reEV`. -/
theorem reEV_eq_rmse_div {I H : ℕ} [Nonempty (Fin I)] [Nonempty (Fin H)]
    (a p : Fin I → Fin H → ℝ) : reEV a p =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry p) (Function.uncurry a) /
        NumericalAnalysis.rootMeanSquareError (Function.uncurry a) 0 :=
  NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div _ _

/-- Fractional cost reduction `(b - s) / b` (Section 6.1, line 590). -/
noncomputable def costReductionFraction (b s : ℝ) : ℝ := (b - s) / b
lemma costReductionFraction_def (b s : ℝ) : costReductionFraction b s = (b - s) / b := rfl
@[simp, grind =] lemma costReductionFraction_apply (b s : ℝ) :
    costReductionFraction b s = (b - s) / b := rfl
/-- Percentage cost reduction `100 * (b - s) / b` (Section 6.1). -/
noncomputable def costReductionPercent (b s : ℝ) : ℝ := 100 * costReductionFraction b s
lemma costReductionPercent_def (b s : ℝ) :
    costReductionPercent b s = 100 * costReductionFraction b s := rfl
@[simp, grind =] lemma costReductionPercent_apply (b s : ℝ) :
    costReductionPercent b s = 100 * costReductionFraction b s := rfl
/-- Nonnegativity of `costReductionFraction` when `s ≤ b` and `0 ≤ b`. -/
theorem costReductionFraction_nonneg {b s : ℝ} (hb : 0 ≤ b) (hle : s ≤ b) :
    0 ≤ costReductionFraction b s := div_nonneg (sub_nonneg.mpr hle) hb
/-- Nonnegativity of `costReductionPercent` when `s ≤ b` and `0 ≤ b`. -/
theorem costReductionPercent_nonneg {b s : ℝ} (hb : 0 ≤ b) (hle : s ≤ b) :
    0 ≤ costReductionPercent b s := mul_nonneg (by norm_num) (costReductionFraction_nonneg hb hle)
/-- Marginal contribution of an omitted value stream (Section 6.1, lines 607, 613). -/
noncomputable def marginalContribution (b v w : ℝ) : ℝ :=
  costReductionPercent b v - costReductionPercent b w
lemma marginalContribution_def (b v w : ℝ) :
    marginalContribution b v w = costReductionPercent b v - costReductionPercent b w := rfl
@[simp, grind =] lemma marginalContribution_apply (b v w : ℝ) :
    marginalContribution b v w = costReductionPercent b v - costReductionPercent b w := rfl
/-- Algebraic identity `marginalContribution b v w = 100 * (w - v) / b`. -/
theorem marginalContribution_eq (b v w : ℝ) :
    marginalContribution b v w = 100 * (w - v) / b := by
  rw [marginalContribution_apply, costReductionPercent_apply, costReductionPercent_apply,
    costReductionFraction_apply, costReductionFraction_apply]; ring
/-- Nonnegativity of `marginalContribution` when `0 ≤ b` and `v ≤ w`. -/
theorem marginalContribution_nonneg {b v w : ℝ} (hb : 0 ≤ b) (hle : v ≤ w) :
    0 ≤ marginalContribution b v w := by
  rw [marginalContribution_eq]; exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hb

end PerformanceMetrics

end Papers.arxiv_2502_09290
