module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Simon Camal, Arthur Lett,
   Guillaume Bontron, Jalal Kazempour, Georges Kariniotakis, "A Scenario-Spatial Decomposition
   Approach With a Performance Guarantee for the Combined Bidding of Cascaded Hydropower and
   Renewables", arXiv:2511.05418, https://arxiv.org/abs/2511.05418v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centralized Stochastic CHPP-vRES Bidding Model

Formalizes the centralized mixed-integer linear programming (MILP) co-optimization problem and
its linear programming (LP) relaxation from Section 2.1–2.2 of Santosuosso et al.
(`arXiv:2511.05418`), modeling a virtual power plant (VPP) comprising cascaded hydropower plants
(CHPP), wind farms, and solar farms participating in a day-ahead electricity market under dual
imbalance pricing and non-decreasing price-quantity bidding curves.

## Main declarations

- `CascadeVPP`, `CascadeVPP.IsWellPosed`: system parameters and standing physical assumptions.
- `CentralizedVar`, `CascadeVPP.inflow`, `CascadeVPP.outflow`, `CascadeVPP.head`,
  `CascadeVPP.nonlinearHydroPower`, `CascadeVPP.objective`: decision variables, derived physical
  quantities, and day-ahead expected net cost objective.
- `CascadeVPP.IsCentralizedFeasible`, `CascadeVPP.IsCentralizedLPRelaxFeasible`,
  `CascadeVPP.centralizedOptVal`, `CascadeVPP.lpRelaxOptVal`: MILP and LP-relaxation feasible
  sets and infimal optimal values.
- `CascadeVPP.satisfiesOperationalCurve_iff_exists_segment`: exact segment characterization of
  the Big-$M$ piecewise-linear operational curve constraints.
- `CascadeVPP.qBr_eq_zero_of_lt_zFblMax`: safety characterization showing barrage discharge
  vanishes whenever the forebay water level is strictly below full capacity.
- `CascadeVPP.nonlinearHydroPower_satisfiesMcCormick`, `CascadeVPP.mccormick_abs_error_le`,
  `CascadeVPP.mccormick_example_error_bound`: validity and worst-case error bound of the
  McCormick convex envelope for bilinear hydropower generation.
- `CascadeVPP.bddBelow_centralizedLPRelaxObj`, `CascadeVPP.bddBelow_centralizedObj`:
  boundedness below of the objective on feasible schedules under nonnegative imbalance prices.

## Source correspondence

- `bare_jrnl_new_sample4.tex:207–372` (Section 2.1–2.2, Eqs. `(1)`–`(19)`): complete centralized
  formulation and physical/linearization lemmas.

## Formalization Notes

- Uses 0-indexed `Fin T` with `[NeZero T]` and explicit pre-horizon lag parameters (`qTrInit`,
  `qBrPre`, `qTrPre`) for `t = 0` and `t < \tau`, requires `0 < sOc n` for operational-curve
  segments, and makes standard dual-pricing imbalance nonnegativity (`0 ≤ deltaUp`,
  `0 ≤ deltaDown`) explicit in `SatisfiesPowerBalance`.
-/

public section

namespace Papers.arxiv_2511_05418

open Optimization

section ModelParameters

/-- Physical, market, and discretization parameters for the cascaded hydropower and variable
renewable energy virtual power plant (VPP) bidding model. -/
@[ext]
structure CascadeVPP (N T Ω : ℕ) (sOc : Fin N → ℕ) where
  /-- Every hydropower plant has at least one operational-curve inflow segment. -/
  sOcPos : ∀ n, 0 < sOc n
  /-- Acceleration due to gravity `g` (m/s²). -/
  gravity : ℝ
  /-- Water density `w` (kg/m³). -/
  waterDensity : ℝ
  /-- Turbine efficiency `η^tr_n` (-). -/
  etaTr : Fin N → ℝ
  /-- Minimum hydraulic head `\underline{H}_n` (m). -/
  hMin : Fin N → ℝ
  /-- Maximum hydraulic head `\overline{H}_n` (m). -/
  hMax : Fin N → ℝ
  /-- Maximum hydropower capacity `\overline{P}^H_{n,ω,t}` (MW). -/
  pHMax : Fin N → Fin Ω → Fin T → ℝ
  /-- Minimum barrage discharge `\underline{Q}^{br}_n` (m³/s). -/
  qBrMin : Fin N → ℝ
  /-- Minimum turbine discharge `\underline{Q}^{tr}_n` (m³/s). -/
  qTrMin : Fin N → ℝ
  /-- Maximum turbine discharge `\overline{Q}^{tr}_n` (m³/s). -/
  qTrMax : Fin N → ℝ
  /-- Turbine outflow ramp limit `\Delta q^{tr}_n` (m³/s). -/
  dqTrMax : Fin N → ℝ
  /-- Initial (and terminal) forebay water level `Z^{fbl,0}_n` (m). -/
  zFblInit : Fin N → ℝ
  /-- Constant tailrace water level `Z^{tlr}_n` (m). -/
  zTlr : Fin N → ℝ
  /-- Operational curve inflow segment breakpoints `Q^{in}_{n,i}` (m³/s). -/
  qInSeg : ∀ n, Fin (sOc n + 1) → ℝ
  /-- Minimum forebay level `\underline{Z}^{fbl}_{n,i}` on segment `i` (m). -/
  zFblSegMin : ∀ n, Fin (sOc n) → ℝ
  /-- Maximum forebay level `\overline{Z}^{fbl}_{n,i}` on segment `i` (m). -/
  zFblSegMax : ∀ n, Fin (sOc n) → ℝ
  /-- Reservoir surface area `S_{n,ω,t}` (m²). -/
  surfArea : Fin N → Fin Ω → Fin T → ℝ
  /-- Sampling period `\Delta_T` (s). -/
  dt : ℝ
  /-- Scenario probabilities `P_ω` (-). -/
  prob : Fin Ω → ℝ
  /-- Forecast of external river/tributary inflow `\hat{Q}^{ext}_{n,ω,t}` (m³/s). -/
  qExt : Fin N → Fin Ω → Fin T → ℝ
  /-- Forecast of wind farm output `\hat{P}^W_{ω,t}` (MW). -/
  pWind : Fin Ω → Fin T → ℝ
  /-- Forecast of solar farm output `\hat{P}^S_{ω,t}` (MW). -/
  pSolar : Fin Ω → Fin T → ℝ
  /-- Forecast of day-ahead energy price `\hat{π}^E_{ω,t}` (EUR/MWh). -/
  piE : Fin Ω → Fin T → ℝ
  /-- Forecast of positive imbalance penalty price `\hat{π}^{E↑}_{ω,t}` (EUR/MWh). -/
  piEUp : Fin Ω → Fin T → ℝ
  /-- Forecast of negative imbalance penalty price `\hat{π}^{E↓}_{ω,t}` (EUR/MWh). -/
  piEDown : Fin Ω → Fin T → ℝ
  /-- Barrage water travel delay `\tau^{br}_{n-1,n}` in discrete time steps. -/
  tauBr : Fin N → ℕ
  /-- Turbine water travel delay `\tau^{tr}_{n-1,n}` in discrete time steps. -/
  tauTr : Fin N → ℕ
  /-- Initial turbine discharge before time step `0` (m³/s). -/
  qTrInit : Fin N → Fin Ω → ℝ
  /-- Pre-horizon barrage discharge at lag `d > 0` before time step `0` (m³/s). -/
  qBrPre : Fin N → Fin Ω → ℕ → ℝ
  /-- Pre-horizon turbine discharge at lag `d > 0` before time step `0` (m³/s). -/
  qTrPre : Fin N → Fin Ω → ℕ → ℝ
  /-- Big-`M` constant `M^{oc}` for operational curve linearization. -/
  mOc : ℝ
  /-- Big-`M` constant `M^{br}` for barrage safety constraints. -/
  mBr : ℝ

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ}

/-- Maximum upper forebay water level `\max_{i \in S^{oc}_n} \overline{Z}^{fbl}_{n,i}` for
plant `n`. -/
def maxZFblMax (M : CascadeVPP N T Ω sOc) (n : Fin N) : ℝ :=
  Finset.univ.sup' ⟨⟨0, M.sOcPos n⟩, Finset.mem_univ _⟩ (M.zFblSegMax n)

lemma maxZFblMax_def (M : CascadeVPP N T Ω sOc) (n : Fin N) :
    M.maxZFblMax n =
      Finset.univ.sup' ⟨⟨0, M.sOcPos n⟩, Finset.mem_univ _⟩ (M.zFblSegMax n) := by rfl

lemma zFblSegMax_le_maxZFblMax (M : CascadeVPP N T Ω sOc) (n : Fin N) (i : Fin (sOc n)) :
    M.zFblSegMax n i ≤ M.maxZFblMax n :=
  Finset.le_sup' (M.zFblSegMax n) (Finset.mem_univ i)

/-- Standing physical and numerical well-posedness assumptions for `CascadeVPP`. -/
structure IsWellPosed (M : CascadeVPP N T Ω sOc) : Prop where
  gravity_pos : 0 < M.gravity
  waterDensity_pos : 0 < M.waterDensity
  etaTr_pos : ∀ n, 0 < M.etaTr n
  dt_pos : 0 < M.dt
  surfArea_pos : ∀ n ω t, 0 < M.surfArea n ω t
  prob_nonneg : ∀ ω, 0 ≤ M.prob ω
  sum_prob_eq_one : ∑ ω, M.prob ω = 1
  qTrBounds_le : ∀ n, M.qTrMin n ≤ M.qTrMax n
  hBounds_le : ∀ n, M.hMin n ≤ M.hMax n
  pHMax_nonneg : ∀ n ω t, 0 ≤ M.pHMax n ω t
  qBrMin_nonneg : ∀ n, 0 ≤ M.qBrMin n
  dqTrMax_nonneg : ∀ n, 0 ≤ M.dqTrMax n
  qInSeg_mono : ∀ n (i : Fin (sOc n)), M.qInSeg n i.castSucc ≤ M.qInSeg n i.succ
  qInSeg_zero_nonneg : ∀ n, 0 ≤ M.qInSeg n ⟨0, Nat.succ_pos _⟩
  zFblSeg_le : ∀ n i, M.zFblSegMin n i ≤ M.zFblSegMax n i
  maxZFblMax_pos : ∀ n, 0 < M.maxZFblMax n
  mOc_pos : 0 < M.mOc
  mBr_nonneg : 0 ≤ M.mBr

/-- Hydropower linear conversion coefficient `C_n = 10^{-6} w g \eta^{tr}_n`. -/
noncomputable def powerCoeff (M : CascadeVPP N T Ω sOc) (n : Fin N) : ℝ :=
  (10 : ℝ) ^ (-(6 : ℤ)) * M.waterDensity * M.gravity * M.etaTr n

lemma powerCoeff_def (M : CascadeVPP N T Ω sOc) (n : Fin N) :
    M.powerCoeff n = (10 : ℝ) ^ (-(6 : ℤ)) * M.waterDensity * M.gravity * M.etaTr n := by rfl

lemma powerCoeff_pos (M : CascadeVPP N T Ω sOc) (hM : M.IsWellPosed) (n : Fin N) :
    0 < M.powerCoeff n := by
  rw [powerCoeff_def]
  have hg := hM.gravity_pos
  have hw := hM.waterDensity_pos
  have heta := hM.etaTr_pos n
  positivity

end CascadeVPP

end ModelParameters

section VariablesAndConstraints

/-- Decision variable vector `\boldsymbol{z}` of the centralized MILP bidding problem. -/
@[ext]
structure CentralizedVar (N T Ω : ℕ) (sOc : Fin N → ℕ) where
  /-- Energy offer `e_{ω,t}` (MWh). -/
  e : Fin Ω → Fin T → ℝ
  /-- Positive imbalance `\delta^{E↑}_{ω,t}` (MWh). -/
  deltaUp : Fin Ω → Fin T → ℝ
  /-- Negative imbalance `\delta^{E↓}_{ω,t}` (MWh). -/
  deltaDown : Fin Ω → Fin T → ℝ
  /-- Turbine outflow `q^{tr}_{n,ω,t}` (m³/s). -/
  qTr : Fin N → Fin Ω → Fin T → ℝ
  /-- Barrage outflow `q^{br}_{n,ω,t}` (m³/s). -/
  qBr : Fin N → Fin Ω → Fin T → ℝ
  /-- Forebay water level `z^{fbl}_{n,ω,t}` (m). -/
  zFbl : Fin N → Fin Ω → Fin T → ℝ
  /-- Hydropower output `p^H_{n,ω,t}` (MW). -/
  pH : Fin N → Fin Ω → Fin T → ℝ
  /-- Barrage safety binary variable `b^{br}_{n,ω,t}`. -/
  bBr : Fin N → Fin Ω → Fin T → ℝ
  /-- Operational curve segment binary variable `b^{oc}_{n,ω,t,i}`. -/
  bOc : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

/-- Previous-step forebay water level `z^{fbl}_{n,ω,t-1}`, returning `Z^{fbl,0}_n` at `t = 0`. -/
def prevZFbl (zFbl : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) : ℝ :=
  if _ht : t.val = 0 then M.zFblInit n
  else zFbl n ω ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

lemma prevZFbl_def (zFbl : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    M.prevZFbl zFbl n ω t =
      if _ht : t.val = 0 then M.zFblInit n
      else zFbl n ω ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by rfl

/-- Previous-step turbine outflow `q^{tr}_{n,ω,t-1}`, returning `qTrInit n ω` at `t = 0`. -/
def prevQTr (qTr : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) : ℝ :=
  if _ht : t.val = 0 then M.qTrInit n ω
  else qTr n ω ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

lemma prevQTr_def (qTr : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    M.prevQTr qTr n ω t =
      if _ht : t.val = 0 then M.qTrInit n ω
      else qTr n ω ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by rfl

/-- Delayed upstream barrage discharge arriving at plant `n` at `(ω, t)`. -/
def delayedUpstreamBr (qBrUp : Fin Ω → Fin T → ℝ) (n nPrev : Fin N) (ω : Fin Ω)
    (t : Fin T) : ℝ :=
  if _hτ : M.tauBr n ≤ t.val then
    qBrUp ω ⟨t.val - M.tauBr n, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  else
    M.qBrPre nPrev ω (M.tauBr n - t.val)

/-- Delayed upstream turbine discharge arriving at plant `n` at `(ω, t)`. -/
def delayedUpstreamTr (qTrUp : Fin Ω → Fin T → ℝ) (n nPrev : Fin N) (ω : Fin Ω)
    (t : Fin T) : ℝ :=
  if _hτ : M.tauTr n ≤ t.val then
    qTrUp ω ⟨t.val - M.tauTr n, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  else
    M.qTrPre nPrev ω (M.tauTr n - t.val)

lemma delayedUpstreamBr_def (qBrUp : Fin Ω → Fin T → ℝ) (n nPrev : Fin N) (ω : Fin Ω)
    (t : Fin T) :
    M.delayedUpstreamBr qBrUp n nPrev ω t =
      if _hτ : M.tauBr n ≤ t.val then
        qBrUp ω ⟨t.val - M.tauBr n, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      else
        M.qBrPre nPrev ω (M.tauBr n - t.val) := by rfl

lemma delayedUpstreamTr_def (qTrUp : Fin Ω → Fin T → ℝ) (n nPrev : Fin N) (ω : Fin Ω)
    (t : Fin T) :
    M.delayedUpstreamTr qTrUp n nPrev ω t =
      if _hτ : M.tauTr n ≤ t.val then
        qTrUp ω ⟨t.val - M.tauTr n, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      else
        M.qTrPre nPrev ω (M.tauTr n - t.val) := by rfl

/-- Local reservoir inflow `q^{in}_{n,ω,t}` expressed in terms of upstream plant discharges
`qBrUp`, `qTrUp` (unused when `n = 0`). -/
def localInflow (qBrUp qTrUp : Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) : ℝ :=
  if _hn : 0 < n.val then
    let nPrev : Fin N := ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
    M.delayedUpstreamBr qBrUp n nPrev ω t +
      M.delayedUpstreamTr qTrUp n nPrev ω t + M.qExt n ω t
  else
    M.qExt n ω t

/-- Reservoir inflow `q^{in}_{n,ω,t}` combining external inflow and delayed upstream flows. -/
def inflow (qBr qTr : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) : ℝ :=
  if _hn : 0 < n.val then
    let nPrev : Fin N := ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
    M.localInflow (qBr nPrev) (qTr nPrev) n ω t
  else
    M.qExt n ω t

lemma inflow_eq_localInflow (qBr qTr : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω)
    (t : Fin T) :
    M.inflow qBr qTr n ω t =
      if _hn : 0 < n.val then
        let nPrev : Fin N := ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
        M.localInflow (qBr nPrev) (qTr nPrev) n ω t
      else
        M.qExt n ω t := by rfl

lemma localInflow_zero (qBrUp qTrUp : Fin Ω → Fin T → ℝ) (n : Fin N) (hn : n.val = 0)
    (ω : Fin Ω) (t : Fin T) :
    M.localInflow qBrUp qTrUp n ω t = M.qExt n ω t := by
  simp [localInflow, hn]

/-- Total reservoir outflow `q^{out}_{n,ω,t} = q^{br}_{n,ω,t} + q^{tr}_{n,ω,t}`. -/
def outflow (qBr qTr : Fin Ω → Fin T → ℝ) (ω : Fin Ω) (t : Fin T) : ℝ :=
  qBr ω t + qTr ω t

lemma outflow_def (qBr qTr : Fin Ω → Fin T → ℝ) (ω : Fin Ω) (t : Fin T) :
    CascadeVPP.outflow qBr qTr ω t = qBr ω t + qTr ω t := by rfl

/-- Net hydraulic head `h_{n,ω,t} = z^{fbl}_{n,ω,t} - Z^{tlr}_n`. -/
def head (zFbl : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) : ℝ :=
  zFbl n ω t - M.zTlr n

/-- Exact bilinear hydropower generation `w g \eta^{tr}_n q^{tr}_{n,ω,t} h_{n,ω,t} 10^{-6}`. -/
noncomputable def nonlinearHydroPower (n : Fin N) (qTrVal hVal : ℝ) : ℝ :=
  M.powerCoeff n * qTrVal * hVal

lemma nonlinearHydroPower_def (n : Fin N) (qTrVal hVal : ℝ) :
    M.nonlinearHydroPower n qTrVal hVal = M.powerCoeff n * qTrVal * hVal := by rfl

/-- Centralized day-ahead objective function `J` representing expected net cost. -/
def objective (e deltaUp deltaDown : Fin Ω → Fin T → ℝ) : ℝ :=
  ∑ ω : Fin Ω, ∑ t : Fin T,
    M.prob ω * (M.piEUp ω t * deltaUp ω t - M.piEDown ω t * deltaDown ω t - M.piE ω t * e ω t)

lemma objective_def (e deltaUp deltaDown : Fin Ω → Fin T → ℝ) :
    M.objective e deltaUp deltaDown =
      ∑ ω : Fin Ω, ∑ t : Fin T,
        M.prob ω *
          (M.piEUp ω t * deltaUp ω t - M.piEDown ω t * deltaDown ω t - M.piE ω t * e ω t) := by rfl

/-- Forebay volume balance dynamics and initial/terminal water level equality for plant `n` in
scenario `ω`. -/
noncomputable def SatisfiesForebayDynamics [NeZero T]
    (qIn qOut zFbl : Fin T → ℝ) (n : Fin N) (ω : Fin Ω) : Prop :=
  (∀ t : Fin T,
    zFbl t =
      (if _ht : t.val = 0 then M.zFblInit n
        else zFbl ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) +
        (qIn t - qOut t) * M.dt / M.surfArea n ω t) ∧
    zFbl ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ = M.zFblInit n

/-- Piecewise-linear operational curve Big-`M` and forebay-limit constraints for plant `n`. -/
def SatisfiesOperationalCurve (n : Fin N) (qIn zFbl : ℝ) (bOc : Fin (sOc n) → ℝ) : Prop :=
  (∀ i : Fin (sOc n), bOc i * M.qInSeg n i.castSucc ≤ qIn) ∧
  (∀ i : Fin (sOc n),
    qIn < bOc i * M.qInSeg n i.succ + (1 - bOc i) * M.mOc) ∧
  (∑ i : Fin (sOc n), bOc i = 1) ∧
  ((∑ i : Fin (sOc n), M.zFblSegMin n i * bOc i) ≤ zFbl ∧
    zFbl ≤ ∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i)

/-- Turbine discharge ramping limits for plant `n` in scenario `ω`. -/
def SatisfiesRampLimit (qTr : Fin T → ℝ) (n : Fin N) (ω : Fin Ω) : Prop :=
  ∀ t : Fin T,
    let qPrev := if _ht : t.val = 0 then M.qTrInit n ω
      else qTr ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    qTr t - qPrev ≤ M.dqTrMax n ∧ qPrev - qTr t ≤ M.dqTrMax n

/-- Barrage safety constraints for plant `n` at `(ω, t)`. -/
noncomputable def SatisfiesBarrageSafety (n : Fin N) (qBr zFbl bBr : ℝ)
    (bOc : Fin (sOc n) → ℝ) : Prop :=
  bBr * M.qBrMin n ≤ qBr ∧
  qBr ≤ bBr * M.mBr ∧
  bBr ≤ 1 - ((∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i) - zFbl) / M.maxZFblMax n

/-- Turbine discharge box limits for plant `n`. -/
def SatisfiesTurbineBounds (qTr : ℝ) (n : Fin N) : Prop :=
  M.qTrMin n ≤ qTr ∧ qTr ≤ M.qTrMax n

/-- McCormick convex envelope linearization for hydropower output `pH` in terms of turbine
discharge `qTr` and hydraulic head `h`. -/
noncomputable def SatisfiesMcCormickHydro (pH qTr h : ℝ) (n : Fin N) : Prop :=
  let c := M.powerCoeff n
  c * (M.qTrMin n * h + M.hMin n * qTr - M.qTrMin n * M.hMin n) ≤ pH ∧
  c * (M.qTrMax n * h + M.hMax n * qTr - M.qTrMax n * M.hMax n) ≤ pH ∧
  pH ≤ c * (M.qTrMin n * h + M.hMax n * qTr - M.qTrMin n * M.hMax n) ∧
  pH ≤ c * (M.qTrMax n * h + M.hMin n * qTr - M.qTrMax n * M.hMin n)

/-- Admissible hydropower output bounds for plant `n` at `(ω, t)`. -/
def SatisfiesPowerLimits (pH : ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) : Prop :=
  0 ≤ pH ∧ pH ≤ M.pHMax n ω t

/-- VPP power balance constraint and nonnegative dual-pricing imbalances at `(ω, t)`. -/
def SatisfiesPowerBalance (pH : Fin N → ℝ) (e deltaUp deltaDown : ℝ)
    (ω : Fin Ω) (t : Fin T) : Prop :=
  (∑ n : Fin N, pH n + M.pWind ω t + M.pSolar ω t) * M.dt - e - deltaDown + deltaUp = 0 ∧
  0 ≤ deltaUp ∧ 0 ≤ deltaDown

/-- Non-decreasing price-quantity bidding curve monotonicity at time `t`. -/
def SatisfiesBiddingCurveMonotonicity (e : Fin Ω → ℝ) (t : Fin T) : Prop :=
  ∀ ω ω' : Fin Ω, ω' ≠ ω → (M.piE ω t - M.piE ω' t) * (e ω - e ω') ≥ 0

/-- Local hydropower constraints for plant `n` and scenario `ω` (with binary variables),
defining the local feasible set `\Gamma_{n,\omega}`. -/
noncomputable def SatisfiesLocalHydroPlant [NeZero T] (n : Fin N) (ω : Fin Ω)
    (qBrUp qTrUp qBr qTr zFbl pH bBr : Fin T → ℝ)
    (bOc : Fin T → Fin (sOc n) → ℝ) : Prop :=
  M.SatisfiesForebayDynamics
      (fun t ↦ M.localInflow (fun _ ↦ qBrUp) (fun _ ↦ qTrUp) n ω t)
      (fun t ↦ qBr t + qTr t) zFbl n ω ∧
    M.SatisfiesRampLimit qTr n ω ∧
    ∀ t : Fin T,
      let qInVal := M.localInflow (fun _ ↦ qBrUp) (fun _ ↦ qTrUp) n ω t
      let hVal := zFbl t - M.zTlr n
      M.SatisfiesOperationalCurve n qInVal (zFbl t) (bOc t) ∧
      M.SatisfiesBarrageSafety n (qBr t) (zFbl t) (bBr t) (bOc t) ∧
      M.SatisfiesTurbineBounds (qTr t) n ∧
      M.SatisfiesMcCormickHydro (pH t) (qTr t) hVal n ∧
      M.SatisfiesPowerLimits (pH t) n ω t ∧
      IsBinary (bBr t) ∧
      (∀ i : Fin (sOc n), IsBinary (bOc t i))

/-- Centralized MILP feasibility for decision vector `z`. -/
noncomputable def IsCentralizedFeasible [NeZero T] (z : CentralizedVar N T Ω sOc) : Prop :=
  (∀ n ω,
    M.SatisfiesForebayDynamics
      (fun t ↦ M.inflow z.qBr z.qTr n ω t)
      (fun t ↦ z.qBr n ω t + z.qTr n ω t) (z.zFbl n ω) n ω) ∧
  (∀ n ω, M.SatisfiesRampLimit (z.qTr n ω) n ω) ∧
  (∀ n ω t,
    M.SatisfiesOperationalCurve n (M.inflow z.qBr z.qTr n ω t) (z.zFbl n ω t)
      (z.bOc n ω t)) ∧
  (∀ n ω t,
    M.SatisfiesBarrageSafety n (z.qBr n ω t) (z.zFbl n ω t) (z.bBr n ω t) (z.bOc n ω t)) ∧
  (∀ n ω t, M.SatisfiesTurbineBounds (z.qTr n ω t) n) ∧
  (∀ n ω t, M.SatisfiesMcCormickHydro (z.pH n ω t) (z.qTr n ω t) (M.head z.zFbl n ω t) n) ∧
  (∀ n ω t, M.SatisfiesPowerLimits (z.pH n ω t) n ω t) ∧
  (∀ n ω t, IsBinary (z.bBr n ω t) ∧ ∀ i, IsBinary (z.bOc n ω t i)) ∧
  (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ z.pH n ω t) (z.e ω t)
    (z.deltaUp ω t) (z.deltaDown ω t) ω t) ∧
  (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ z.e ω t) t)

/-- Linear programming (LP) relaxation of the centralized MILP, relaxing binary variables
`b^{br}, b^{oc} \in \{0, 1\}` to the unit interval `[0, 1]`. -/
noncomputable def IsCentralizedLPRelaxFeasible [NeZero T]
    (z : CentralizedVar N T Ω sOc) : Prop :=
  (∀ n ω,
    M.SatisfiesForebayDynamics
      (fun t ↦ M.inflow z.qBr z.qTr n ω t)
      (fun t ↦ z.qBr n ω t + z.qTr n ω t) (z.zFbl n ω) n ω) ∧
  (∀ n ω, M.SatisfiesRampLimit (z.qTr n ω) n ω) ∧
  (∀ n ω t,
    M.SatisfiesOperationalCurve n (M.inflow z.qBr z.qTr n ω t) (z.zFbl n ω t)
      (z.bOc n ω t)) ∧
  (∀ n ω t,
    M.SatisfiesBarrageSafety n (z.qBr n ω t) (z.zFbl n ω t) (z.bBr n ω t) (z.bOc n ω t)) ∧
  (∀ n ω t, M.SatisfiesTurbineBounds (z.qTr n ω t) n) ∧
  (∀ n ω t, M.SatisfiesMcCormickHydro (z.pH n ω t) (z.qTr n ω t) (M.head z.zFbl n ω t) n) ∧
  (∀ n ω t, M.SatisfiesPowerLimits (z.pH n ω t) n ω t) ∧
  (∀ n ω t, (0 ≤ z.bBr n ω t ∧ z.bBr n ω t ≤ 1) ∧
    ∀ i, 0 ≤ z.bOc n ω t i ∧ z.bOc n ω t i ≤ 1) ∧
  (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ z.pH n ω t) (z.e ω t)
    (z.deltaUp ω t) (z.deltaDown ω t) ω t) ∧
  (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ z.e ω t) t)

/-- Every MILP-feasible schedule `z` is feasible for the LP relaxation. -/
theorem IsCentralizedFeasible.lpRelax [NeZero T] {z : CentralizedVar N T Ω sOc}
    (hz : M.IsCentralizedFeasible z) : M.IsCentralizedLPRelaxFeasible z := by
  rcases hz with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun n ω t ↦ ?_, h9, h10⟩
  exact ⟨⟨(h8 n ω t).1.nonneg, (h8 n ω t).1.le_one⟩,
    fun i ↦ ⟨((h8 n ω t).2 i).nonneg, ((h8 n ω t).2 i).le_one⟩⟩

/-- Global optimal objective value `J^\star` of the centralized MILP bidding problem. -/
noncomputable def centralizedOptVal [NeZero T] : ℝ :=
  sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
    M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown}

/-- Optimal objective value `J^{LB,0}` of the LP relaxation of the centralized MILP. -/
noncomputable def lpRelaxOptVal [NeZero T] : ℝ :=
  sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
    M.IsCentralizedLPRelaxFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown}

lemma lpRelaxOptVal_def [NeZero T] :
    M.lpRelaxOptVal =
      sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
        M.IsCentralizedLPRelaxFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown} := by rfl

lemma centralizedOptVal_def [NeZero T] :
    M.centralizedOptVal =
      sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
        M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown} := by rfl

lemma localInflow_def (qBrUp qTrUp : Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    M.localInflow qBrUp qTrUp n ω t =
      if _hn : 0 < n.val then
        let nPrev : Fin N := ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
        M.delayedUpstreamBr qBrUp n nPrev ω t +
          M.delayedUpstreamTr qTrUp n nPrev ω t + M.qExt n ω t
      else
        M.qExt n ω t := by rfl

lemma inflow_def (qBr qTr : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    M.inflow qBr qTr n ω t =
      if _hn : 0 < n.val then
        let nPrev : Fin N := ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
        M.localInflow (qBr nPrev) (qTr nPrev) n ω t
      else
        M.qExt n ω t := by rfl

lemma head_def (zFbl : Fin N → Fin Ω → Fin T → ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    M.head zFbl n ω t = zFbl n ω t - M.zTlr n := by rfl

lemma satisfiesForebayDynamics_def [NeZero T]
    (qIn qOut zFbl : Fin T → ℝ) (n : Fin N) (ω : Fin Ω) :
    M.SatisfiesForebayDynamics qIn qOut zFbl n ω ↔
      (∀ t : Fin T,
        zFbl t =
          (if _ht : t.val = 0 then M.zFblInit n
            else zFbl ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) +
            (qIn t - qOut t) * M.dt / M.surfArea n ω t) ∧
        zFbl ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ = M.zFblInit n := Iff.rfl

lemma satisfiesOperationalCurve_def (n : Fin N) (qIn zFbl : ℝ) (bOc : Fin (sOc n) → ℝ) :
    M.SatisfiesOperationalCurve n qIn zFbl bOc ↔
      (∀ i : Fin (sOc n), bOc i * M.qInSeg n i.castSucc ≤ qIn) ∧
      (∀ i : Fin (sOc n), qIn < bOc i * M.qInSeg n i.succ + (1 - bOc i) * M.mOc) ∧
      (∑ i : Fin (sOc n), bOc i = 1) ∧
      ((∑ i : Fin (sOc n), M.zFblSegMin n i * bOc i) ≤ zFbl ∧
        zFbl ≤ ∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i) := Iff.rfl

lemma satisfiesRampLimit_def (qTr : Fin T → ℝ) (n : Fin N) (ω : Fin Ω) :
    M.SatisfiesRampLimit qTr n ω ↔
      ∀ t : Fin T,
        let qPrev := if _ht : t.val = 0 then M.qTrInit n ω
          else qTr ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
        qTr t - qPrev ≤ M.dqTrMax n ∧ qPrev - qTr t ≤ M.dqTrMax n := Iff.rfl

lemma satisfiesBarrageSafety_def (n : Fin N) (qBr zFbl bBr : ℝ) (bOc : Fin (sOc n) → ℝ) :
    M.SatisfiesBarrageSafety n qBr zFbl bBr bOc ↔
      bBr * M.qBrMin n ≤ qBr ∧
      qBr ≤ bBr * M.mBr ∧
      bBr ≤ 1 - ((∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i) - zFbl) / M.maxZFblMax n :=
  Iff.rfl

lemma satisfiesTurbineBounds_def (qTr : ℝ) (n : Fin N) :
    M.SatisfiesTurbineBounds qTr n ↔ M.qTrMin n ≤ qTr ∧ qTr ≤ M.qTrMax n := Iff.rfl

lemma satisfiesMcCormickHydro_def (pH qTr h : ℝ) (n : Fin N) :
    M.SatisfiesMcCormickHydro pH qTr h n ↔
      let c := M.powerCoeff n
      c * (M.qTrMin n * h + M.hMin n * qTr - M.qTrMin n * M.hMin n) ≤ pH ∧
      c * (M.qTrMax n * h + M.hMax n * qTr - M.qTrMax n * M.hMax n) ≤ pH ∧
      pH ≤ c * (M.qTrMin n * h + M.hMax n * qTr - M.qTrMin n * M.hMax n) ∧
      pH ≤ c * (M.qTrMax n * h + M.hMin n * qTr - M.qTrMax n * M.hMin n) := Iff.rfl

lemma satisfiesPowerLimits_def (pH : ℝ) (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    M.SatisfiesPowerLimits pH n ω t ↔ 0 ≤ pH ∧ pH ≤ M.pHMax n ω t := Iff.rfl

lemma satisfiesPowerBalance_def (pH : Fin N → ℝ) (e deltaUp deltaDown : ℝ)
    (ω : Fin Ω) (t : Fin T) :
    M.SatisfiesPowerBalance pH e deltaUp deltaDown ω t ↔
      (∑ n : Fin N, pH n + M.pWind ω t + M.pSolar ω t) * M.dt - e - deltaDown + deltaUp = 0 ∧
      0 ≤ deltaUp ∧ 0 ≤ deltaDown := Iff.rfl

lemma satisfiesBiddingCurveMonotonicity_def (e : Fin Ω → ℝ) (t : Fin T) :
    M.SatisfiesBiddingCurveMonotonicity e t ↔
      ∀ ω ω' : Fin Ω, ω' ≠ ω → (M.piE ω t - M.piE ω' t) * (e ω - e ω') ≥ 0 := Iff.rfl

lemma satisfiesLocalHydroPlant_def [NeZero T] (n : Fin N) (ω : Fin Ω)
    (qBrUp qTrUp qBr qTr zFbl pH bBr : Fin T → ℝ) (bOc : Fin T → Fin (sOc n) → ℝ) :
    M.SatisfiesLocalHydroPlant n ω qBrUp qTrUp qBr qTr zFbl pH bBr bOc ↔
      M.SatisfiesForebayDynamics
          (fun t ↦ M.localInflow (fun _ ↦ qBrUp) (fun _ ↦ qTrUp) n ω t)
          (fun t ↦ qBr t + qTr t) zFbl n ω ∧
        M.SatisfiesRampLimit qTr n ω ∧
        ∀ t : Fin T,
          let qInVal := M.localInflow (fun _ ↦ qBrUp) (fun _ ↦ qTrUp) n ω t
          let hVal := zFbl t - M.zTlr n
          M.SatisfiesOperationalCurve n qInVal (zFbl t) (bOc t) ∧
          M.SatisfiesBarrageSafety n (qBr t) (zFbl t) (bBr t) (bOc t) ∧
          M.SatisfiesTurbineBounds (qTr t) n ∧
          M.SatisfiesMcCormickHydro (pH t) (qTr t) hVal n ∧
          M.SatisfiesPowerLimits (pH t) n ω t ∧
          IsBinary (bBr t) ∧
          (∀ i : Fin (sOc n), IsBinary (bOc t i)) := Iff.rfl

lemma isCentralizedFeasible_def [NeZero T] (z : CentralizedVar N T Ω sOc) :
    M.IsCentralizedFeasible z ↔
      (∀ n ω,
        M.SatisfiesForebayDynamics
          (fun t ↦ M.inflow z.qBr z.qTr n ω t)
          (fun t ↦ z.qBr n ω t + z.qTr n ω t) (z.zFbl n ω) n ω) ∧
      (∀ n ω, M.SatisfiesRampLimit (z.qTr n ω) n ω) ∧
      (∀ n ω t,
        M.SatisfiesOperationalCurve n (M.inflow z.qBr z.qTr n ω t) (z.zFbl n ω t)
          (z.bOc n ω t)) ∧
      (∀ n ω t,
        M.SatisfiesBarrageSafety n (z.qBr n ω t) (z.zFbl n ω t) (z.bBr n ω t) (z.bOc n ω t)) ∧
      (∀ n ω t, M.SatisfiesTurbineBounds (z.qTr n ω t) n) ∧
      (∀ n ω t, M.SatisfiesMcCormickHydro (z.pH n ω t) (z.qTr n ω t) (M.head z.zFbl n ω t) n) ∧
      (∀ n ω t, M.SatisfiesPowerLimits (z.pH n ω t) n ω t) ∧
      (∀ n ω t, IsBinary (z.bBr n ω t) ∧ ∀ i, IsBinary (z.bOc n ω t i)) ∧
      (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ z.pH n ω t) (z.e ω t)
        (z.deltaUp ω t) (z.deltaDown ω t) ω t) ∧
      (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ z.e ω t) t) := by rfl

lemma isCentralizedLPRelaxFeasible_def [NeZero T] (z : CentralizedVar N T Ω sOc) :
    M.IsCentralizedLPRelaxFeasible z ↔
      (∀ n ω,
        M.SatisfiesForebayDynamics
          (fun t ↦ M.inflow z.qBr z.qTr n ω t)
          (fun t ↦ z.qBr n ω t + z.qTr n ω t) (z.zFbl n ω) n ω) ∧
      (∀ n ω, M.SatisfiesRampLimit (z.qTr n ω) n ω) ∧
      (∀ n ω t,
        M.SatisfiesOperationalCurve n (M.inflow z.qBr z.qTr n ω t) (z.zFbl n ω t)
          (z.bOc n ω t)) ∧
      (∀ n ω t,
        M.SatisfiesBarrageSafety n (z.qBr n ω t) (z.zFbl n ω t) (z.bBr n ω t) (z.bOc n ω t)) ∧
      (∀ n ω t, M.SatisfiesTurbineBounds (z.qTr n ω t) n) ∧
      (∀ n ω t, M.SatisfiesMcCormickHydro (z.pH n ω t) (z.qTr n ω t) (M.head z.zFbl n ω t) n) ∧
      (∀ n ω t, M.SatisfiesPowerLimits (z.pH n ω t) n ω t) ∧
      (∀ n ω t, (0 ≤ z.bBr n ω t ∧ z.bBr n ω t ≤ 1) ∧
        ∀ i, 0 ≤ z.bOc n ω t i ∧ z.bOc n ω t i ≤ 1) ∧
      (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ z.pH n ω t) (z.e ω t)
        (z.deltaUp ω t) (z.deltaDown ω t) ω t) ∧
      (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ z.e ω t) t) := by rfl

end CascadeVPP

end VariablesAndConstraints

section LinearizationLemmas

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

/-- Exact segment characterization of the operational-curve Big-`M` constraints
when `0 ≤ qIn < M^{oc}`. -/
theorem satisfiesOperationalCurve_iff_exists_segment {n : Fin N} {qIn zFbl : ℝ}
    {bOc : Fin (sOc n) → ℝ} (hb : ∀ i, IsBinary (bOc i))
    (hq0 : 0 ≤ qIn) (hqM : qIn < M.mOc) :
    M.SatisfiesOperationalCurve n qIn zFbl bOc ↔
      ∃ iStar : Fin (sOc n),
        bOc iStar = 1 ∧ (∀ i ≠ iStar, bOc i = 0) ∧
        M.qInSeg n iStar.castSucc ≤ qIn ∧ qIn < M.qInSeg n iStar.succ ∧
        M.zFblSegMin n iStar ≤ zFbl ∧ zFbl ≤ M.zFblSegMax n iStar := by
  classical
  constructor
  · rintro ⟨hLo, hHi, hSum, hZLo, hZHi⟩
    have hex : ∃ iStar : Fin (sOc n), bOc iStar = 1 := by
      by_contra hnone
      push Not at hnone
      have hall0 : ∀ i, bOc i = 0 := fun i ↦ (hb i).eq_zero_of_ne_one (hnone i)
      simp only [hall0, Finset.sum_const_zero] at hSum
      norm_num at hSum
    obtain ⟨iStar, hiStar⟩ := hex
    have hother : ∀ i ≠ iStar, bOc i = 0 := by
      intro i hne
      rcases hb i with h0 | h1
      · exact h0
      · exfalso
        have h2 : (2 : ℝ) ≤ ∑ j : Fin (sOc n), bOc j := by
          have hsub : ({iStar, i} : Finset (Fin (sOc n))) ⊆ Finset.univ := Finset.subset_univ _
          have hpair : ∑ j ∈ ({iStar, i} : Finset (Fin (sOc n))), bOc j = 2 := by
            rw [Finset.sum_pair hne.symm, hiStar, h1]
            norm_num
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ (hb j).nonneg)
          linarith
        linarith
    have hLo' : M.qInSeg n iStar.castSucc ≤ qIn := by simpa [hiStar] using hLo iStar
    have hHi' : qIn < M.qInSeg n iStar.succ := by simpa [hiStar] using hHi iStar
    have hzMinEq : ∑ i : Fin (sOc n), M.zFblSegMin n i * bOc i = M.zFblSegMin n iStar := by
      rw [Finset.sum_eq_single iStar]
      · simp [hiStar]
      · intro i _ hne; simp [hother i hne]
      · intro hmem; exact absurd (Finset.mem_univ iStar) hmem
    have hzMaxEq : ∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i = M.zFblSegMax n iStar := by
      rw [Finset.sum_eq_single iStar]
      · simp [hiStar]
      · intro i _ hne; simp [hother i hne]
      · intro hmem; exact absurd (Finset.mem_univ iStar) hmem
    exact ⟨iStar, hiStar, hother, hLo', hHi', by linarith, by linarith⟩
  · rintro ⟨iStar, hiStar, hother, hLo', hHi', hZLo', hZHi'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = iStar
      · subst h; simpa [hiStar] using hLo'
      · simp [hother i h, hq0]
    · intro i
      by_cases h : i = iStar
      · subst h; simpa [hiStar] using hHi'
      · simp [hother i h, hqM]
    · rw [Finset.sum_eq_single iStar]
      · exact hiStar
      · intro i _ hne; exact hother i hne
      · intro hmem; exact absurd (Finset.mem_univ iStar) hmem
    · rw [Finset.sum_eq_single iStar]
      · simpa [hiStar] using hZLo'
      · intro i _ hne; simp [hother i hne]
      · intro hmem; exact absurd (Finset.mem_univ iStar) hmem
    · rw [Finset.sum_eq_single iStar]
      · simpa [hiStar] using hZHi'
      · intro i _ hne; simp [hother i hne]
      · intro hmem; exact absurd (Finset.mem_univ iStar) hmem

/-- Barrage safety property: if the forebay water level `zFbl` is strictly below the active
maximum segment bound `\sum_i \overline{Z}^{fbl}_{n,i} b^{oc}_i` and
`\max_i \overline{Z}^{fbl}_{n,i} > 0`, then the binary barrage flag `b^{br}` must be `0`, forcing
the barrage discharge `q^{br}` to `0`. -/
theorem qBr_eq_zero_of_lt_zFblMax {n : Fin N} {qBr zFbl bBr : ℝ} {bOc : Fin (sOc n) → ℝ}
    (hMaxPos : 0 < M.maxZFblMax n) (hbBr : IsBinary bBr)
    (hsafe : M.SatisfiesBarrageSafety n qBr zFbl bBr bOc)
    (hlt : zFbl < ∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i) :
    bBr = 0 ∧ qBr = 0 := by
  rcases hsafe with ⟨hLo, hHi, hCap⟩
  have hFracPos : 0 < ((∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i) - zFbl) / M.maxZFblMax n :=
    div_pos (sub_pos.mpr hlt) hMaxPos
  have hbLtOne : bBr < 1 := by linarith
  have hb0 : bBr = 0 := hbBr.eq_zero_of_ne_one (ne_of_lt hbLtOne)
  have hq0 : qBr = 0 := by
    rw [hb0, zero_mul] at hLo hHi
    linarith
  exact ⟨hb0, hq0⟩

/-- Validity of the McCormick convex envelope: whenever `0 ≤ C_n`,
`qTr ∈ [\underline{Q}^{tr}_n, \overline{Q}^{tr}_n]`, and `h ∈ [\underline{H}_n, \overline{H}_n]`,
the exact bilinear hydropower output `C_n qTr h` satisfies all four McCormick envelope inequalities.
-/
theorem nonlinearHydroPower_satisfiesMcCormick {n : Fin N} {qTrVal hVal : ℝ}
    (hc : 0 ≤ M.powerCoeff n)
    (hqLo : M.qTrMin n ≤ qTrVal) (hqHi : qTrVal ≤ M.qTrMax n)
    (hhLo : M.hMin n ≤ hVal) (hhHi : hVal ≤ M.hMax n) :
    M.SatisfiesMcCormickHydro (M.nonlinearHydroPower n qTrVal hVal) qTrVal hVal n := by
  unfold SatisfiesMcCormickHydro nonlinearHydroPower
  have h1 : 0 ≤ (qTrVal - M.qTrMin n) * (hVal - M.hMin n) :=
    mul_nonneg (sub_nonneg.mpr hqLo) (sub_nonneg.mpr hhLo)
  have h2 : 0 ≤ (M.qTrMax n - qTrVal) * (M.hMax n - hVal) :=
    mul_nonneg (sub_nonneg.mpr hqHi) (sub_nonneg.mpr hhHi)
  have h3 : 0 ≤ (qTrVal - M.qTrMin n) * (M.hMax n - hVal) :=
    mul_nonneg (sub_nonneg.mpr hqLo) (sub_nonneg.mpr hhHi)
  have h4 : 0 ≤ (M.qTrMax n - qTrVal) * (hVal - M.hMin n) :=
    mul_nonneg (sub_nonneg.mpr hqHi) (sub_nonneg.mpr hhLo)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private lemma min_mul_le_quarter {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (a * x) (b * y) ≤ (a + b) * (x + y) / 4 := by
  have h4ab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h4xy : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hProd : 16 * (a * x * (b * y)) ≤ ((a + b) * (x + y)) ^ 2 := by
    have hmul : (4 * (a * b)) * (4 * (x * y)) ≤ (a + b) ^ 2 * (x + y) ^ 2 :=
      mul_le_mul h4ab h4xy (by positivity) (by positivity)
    linarith
  set u := min (a * x) (b * y)
  have hu0 : 0 ≤ u := le_min (mul_nonneg ha hx) (mul_nonneg hb hy)
  have huSq : u ^ 2 ≤ a * x * (b * y) := by
    rcases le_total (a * x) (b * y) with h | h
    · have hu : u = a * x := min_eq_left h
      rw [hu, sq]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg ha hx)
    · have hu : u = b * y := min_eq_right h
      rw [hu, sq, mul_comm (a * x) (b * y)]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg hb hy)
  have h4u : (4 * u) ^ 2 ≤ ((a + b) * (x + y)) ^ 2 := by linarith
  have hrhs : 0 ≤ (a + b) * (x + y) := by positivity
  nlinarith [sq_nonneg ((a + b) * (x + y) - 4 * u)]

/-- Worst-case McCormick approximation error bound: for any `(pH, qTr, h)` satisfying the
McCormick envelope on the box `[\underline{Q}^{tr}_n, \overline{Q}^{tr}_n] ×
[\underline{H}_n, \overline{H}_n]` with `0 ≤ C_n`,
`|pH - C_n qTr h| ≤ (C_n / 4) * (\overline{Q}^{tr}_n - \underline{Q}^{tr}_n) *
(\overline{H}_n - \underline{H}_n)`. -/
theorem mccormick_abs_error_le {n : Fin N} {pH qTrVal hVal : ℝ}
    (hc : 0 ≤ M.powerCoeff n)
    (hqLo : M.qTrMin n ≤ qTrVal) (hqHi : qTrVal ≤ M.qTrMax n)
    (hhLo : M.hMin n ≤ hVal) (hhHi : hVal ≤ M.hMax n)
    (hmc : M.SatisfiesMcCormickHydro pH qTrVal hVal n) :
    |pH - M.nonlinearHydroPower n qTrVal hVal| ≤
      M.powerCoeff n * (M.qTrMax n - M.qTrMin n) * (M.hMax n - M.hMin n) / 4 := by
  rcases hmc with ⟨hL1, hL2, hU1, hU2⟩
  unfold nonlinearHydroPower
  set c := M.powerCoeff n
  set a := qTrVal - M.qTrMin n
  set b := M.qTrMax n - qTrVal
  set x := hVal - M.hMin n
  set y := M.hMax n - hVal
  have ha : 0 ≤ a := sub_nonneg.mpr hqLo
  have hb : 0 ≤ b := sub_nonneg.mpr hqHi
  have hx : 0 ≤ x := sub_nonneg.mpr hhLo
  have hy : 0 ≤ y := sub_nonneg.mpr hhHi
  have hDiffLo1 : -(c * (a * x)) ≤ pH - c * qTrVal * hVal := by
    have heq : c * (M.qTrMin n * hVal + M.hMin n * qTrVal - M.qTrMin n * M.hMin n) -
        c * qTrVal * hVal = -(c * (a * x)) := by dsimp only [a, x]; ring
    linarith
  have hDiffLo2 : -(c * (b * y)) ≤ pH - c * qTrVal * hVal := by
    have heq : c * (M.qTrMax n * hVal + M.hMax n * qTrVal - M.qTrMax n * M.hMax n) -
        c * qTrVal * hVal = -(c * (b * y)) := by dsimp only [b, y]; ring
    linarith
  have hDiffHi1 : pH - c * qTrVal * hVal ≤ c * (a * y) := by
    have heq : c * (M.qTrMin n * hVal + M.hMax n * qTrVal - M.qTrMin n * M.hMax n) -
        c * qTrVal * hVal = c * (a * y) := by dsimp only [a, y]; ring
    linarith
  have hDiffHi2 : pH - c * qTrVal * hVal ≤ c * (b * x) := by
    have heq : c * (M.qTrMax n * hVal + M.hMin n * qTrVal - M.qTrMax n * M.hMin n) -
        c * qTrVal * hVal = c * (b * x) := by dsimp only [b, x]; ring
    linarith
  have hAB : a + b = M.qTrMax n - M.qTrMin n := by dsimp only [a, b]; ring
  have hXY : x + y = M.hMax n - M.hMin n := by dsimp only [x, y]; ring
  have hUpper : pH - c * qTrVal * hVal ≤
      c * (M.qTrMax n - M.qTrMin n) * (M.hMax n - M.hMin n) / 4 := by
    have hProd : min (a * y) (b * x) ≤ (a + b) * (x + y) / 4 := by
      rw [add_comm x y]
      exact min_mul_le_quarter ha hb hy hx
    have hMinLe : pH - c * qTrVal * hVal ≤ c * min (a * y) (b * x) := by
      rw [mul_min_of_nonneg _ _ hc]
      exact le_min hDiffHi1 hDiffHi2
    calc
      pH - c * qTrVal * hVal ≤ c * min (a * y) (b * x) := hMinLe
      _ ≤ c * ((a + b) * (x + y) / 4) := mul_le_mul_of_nonneg_left hProd hc
      _ = c * (M.qTrMax n - M.qTrMin n) * (M.hMax n - M.hMin n) / 4 := by
        rw [hAB, hXY]; ring
  have hLower : -(c * (M.qTrMax n - M.qTrMin n) * (M.hMax n - M.hMin n) / 4) ≤
      pH - c * qTrVal * hVal := by
    have hProd : min (a * x) (b * y) ≤ (a + b) * (x + y) / 4 :=
      min_mul_le_quarter ha hb hx hy
    have hNegMin : -(c * min (a * x) (b * y)) ≤ pH - c * qTrVal * hVal := by
      rw [mul_min_of_nonneg _ _ hc]
      rcases le_total (c * (a * x)) (c * (b * y)) with h | h
      · rw [min_eq_left h]; exact hDiffLo1
      · rw [min_eq_right h]; exact hDiffLo2
    have hBound : c * min (a * x) (b * y) ≤
        c * (M.qTrMax n - M.qTrMin n) * (M.hMax n - M.hMin n) / 4 := by
      calc
        c * min (a * x) (b * y) ≤ c * ((a + b) * (x + y) / 4) :=
          mul_le_mul_of_nonneg_left hProd hc
        _ = c * (M.qTrMax n - M.qTrMin n) * (M.hMax n - M.hMin n) / 4 := by
          rw [hAB, hXY]; ring
    linarith
  exact abs_le.mpr ⟨hLower, hUpper⟩

/-- Numerical check on the benchmark box (`q^{tr} ∈ [0, 1000]`, `h ∈ [0, 5]`, `\eta^{tr} = 0.95`,
`w = 1000`, `g = 9.81`): the maximum McCormick error is at most `11.65` MW (25% of peak
capacity). -/
theorem mccormick_example_error_bound
    (hPos : ∀ n, 0 < M.powerCoeff n)
    (hw : M.waterDensity = 1000) (hg : M.gravity = 9.81) {n : Fin N}
    (heta : M.etaTr n = 0.95)
    (hqMin : M.qTrMin n = 0) (hqMax : M.qTrMax n = 1000)
    (hhMin : M.hMin n = 0) (hhMax : M.hMax n = 5)
    {pH qTrVal hVal : ℝ}
    (hqLo : 0 ≤ qTrVal) (hqHi : qTrVal ≤ 1000)
    (hhLo : 0 ≤ hVal) (hhHi : hVal ≤ 5)
    (hmc : M.SatisfiesMcCormickHydro pH qTrVal hVal n) :
    |pH - M.nonlinearHydroPower n qTrVal hVal| ≤ 11.65 := by
  have hle := M.mccormick_abs_error_le (hPos n).le (hqMin ▸ hqLo) (hqMax ▸ hqHi)
    (hhMin ▸ hhLo) (hhMax ▸ hhHi) hmc
  have hc : M.powerCoeff n = (10 : ℝ) ^ (-(6 : ℤ)) * 1000 * 9.81 * 0.95 := by
    rw [powerCoeff_def, hw, hg, heta]
  rw [hc, hqMin, hqMax, hhMin, hhMax] at hle
  norm_num at hle
  linarith

/-- Boundedness below of the objective on LP-relaxation feasible schedules when scenario
probabilities are nonnegative and imbalance prices satisfy `\hat{π}^{E↓}_{ω,t} ≤ \hat{π}^E_{ω,t} ≤
\hat{π}^{E↑}_{ω,t}` (as in standard dual-pricing settlements where imbalances are penalized
relative to the day-ahead price). -/
theorem bddBelow_centralizedLPRelaxObj [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t) :
    BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedLPRelaxFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown} := by
  refine ⟨∑ ω : Fin Ω, ∑ t : Fin T,
    -(M.prob ω * (|M.piE ω t| *
      ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|))), ?_⟩
  rintro val ⟨z, hz, rfl⟩
  rcases hz with ⟨_, _, _, _, _, _, hP, _, hBal, _⟩
  rw [objective_def]
  refine Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  have ⟨hEq, hUp0, hDown0⟩ := hBal ω t
  have hUp : M.piE ω t * z.deltaUp ω t ≤ M.piEUp ω t * z.deltaUp ω t :=
    mul_le_mul_of_nonneg_right (hPrices ω t).2 hUp0
  have hDown : M.piEDown ω t * z.deltaDown ω t ≤ M.piE ω t * z.deltaDown ω t :=
    mul_le_mul_of_nonneg_right (hPrices ω t).1 hDown0
  have heEq : z.e ω t =
      (∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t) * M.dt -
        z.deltaDown ω t + z.deltaUp ω t := by linarith
  have hSumAbs :
      |∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t| ≤
        ∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t| := by
    have h1 : |∑ n : Fin N, z.pH n ω t| ≤ ∑ n : Fin N, |M.pHMax n ω t| := by
      calc
        |∑ n : Fin N, z.pH n ω t| = ∑ n : Fin N, z.pH n ω t :=
          abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ (hP n ω t).1)
        _ ≤ ∑ n : Fin N, M.pHMax n ω t := Finset.sum_le_sum fun n _ ↦ (hP n ω t).2
        _ ≤ ∑ n : Fin N, |M.pHMax n ω t| := Finset.sum_le_sum fun n _ ↦ le_abs_self _
    calc
      |∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t|
          ≤ |∑ n : Fin N, z.pH n ω t + M.pWind ω t| + |M.pSolar ω t| := abs_add_le _ _
      _ ≤ |∑ n : Fin N, z.pH n ω t| + |M.pWind ω t| + |M.pSolar ω t| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t| := by linarith
  have hProdAbs :
      M.piE ω t * ((∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t) * M.dt) ≤
        |M.piE ω t| *
          ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|) := by
    calc
      M.piE ω t * ((∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t) * M.dt)
          ≤ |M.piE ω t * ((∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t) * M.dt)| :=
        le_abs_self _
      _ = |M.piE ω t| *
            (|∑ n : Fin N, z.pH n ω t + M.pWind ω t + M.pSolar ω t| * |M.dt|) := by
        rw [abs_mul, abs_mul]
      _ ≤ |M.piE ω t| *
            ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hSumAbs (abs_nonneg M.dt)) (abs_nonneg _)
  have hTermGe :
      -(|M.piE ω t| *
          ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|)) ≤
        M.piEUp ω t * z.deltaUp ω t - M.piEDown ω t * z.deltaDown ω t - M.piE ω t * z.e ω t := by
    rw [heEq]
    linarith
  have hMul := mul_le_mul_of_nonneg_left hTermGe (hProb ω)
  linarith

/-- Boundedness below of the objective on centralized MILP-feasible schedules under nonnegative
probabilities and standard dual-pricing inequalities. -/
theorem bddBelow_centralizedObj [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t) :
    BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown} :=
  (M.bddBelow_centralizedLPRelaxObj hProb hPrices).mono
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.lpRelax, rfl⟩)

end CascadeVPP

end LinearizationLemmas

end Papers.arxiv_2511_05418
