module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.OnlineDPP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Risk-Capped Online Dynamic Programming and Interior-Budget Discontinuity

Appendix A.3 (`subsec:cap-dpp`: `eq:W-def`, `thm:dpp-cap`, `eq:dpp-cap`, and the discontinuity
half of `rem:cap-repair`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms. Bicriteria continuity, local risk repair
regularity, and explicit compact-box discretisation constants appear in
`RiskRepairRegularity.lean`.

## Main declarations

* `OnlineArc.runningRisk`, `OnlineControl.totalRisk`, `cappedOnlineValue`: accrued arc risk
  `R_h(z, P, u, g)`, complete trajectory risk, and the `EReal`-valued risk-capped online value
  `W(z, P, r)` (`eq:W-def`).
* `cappedOnlineValue_of_neg`, `cappedOnlineValue_zero`, `antitone_cappedOnlineValue`,
  `cappedOnlineValue_dpp`: negative-budget `⊤` convention, terminal boundary formula at `z = 0`,
  budget antitonicity, and the small-horizon dynamic programming principle (`thm:dpp-cap`,
  `eq:dpp-cap`).
* `capRepairCounterModel`, `capRepairCounterP0`, `cappedOnlineValue_capRepair_at_half`,
  `cappedOnlineValue_capRepair_below_half`, `not_continuousAt_cappedOnlineValue_interior`:
  finite-valued interior-budget discontinuity of `W(1, P₀, ·)` at `r = 1 / 2 ∈ (0, 1)` when local
  risk repair fails (`rem:cap-repair`).

## Source correspondence

* `main.tex`: Appendix A.3, lines 2519–2560
  (`subsec:cap-dpp`, `eq:W-def`, `thm:dpp-cap`, `eq:dpp-cap`, `rem:cap-repair`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section
variable {G : Type*}

private lemma cv_runningPenalty_val (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl

private lemma cv_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-! ## Accrued Arc Risk, Total Control Risk, and `W(z, P, r)` (`eq:W-def`) -/

section RiskDefs
variable [MeasurableSpace G] {m : DecompressionModel G}

/-- Accrued running risk `R_h(z, P, u, g) = ∫₀ʰ ∑_i φ_i(S_i(t)) dt` along `arc : OnlineArc m z0 h`
(`subsec:cap-dpp`). -/
@[expose] noncomputable def OnlineArc.runningRisk {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  ∫ t in (0 : ℝ)..h, m.runningPenalty (arc.z t) (arc.tissueState P t)

/-- Definitional equality for `OnlineArc.runningRisk`. -/
theorem OnlineArc.runningRisk_def {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    arc.runningRisk P = ∫ t in (0 : ℝ)..h, m.runningPenalty (arc.z t) (arc.tissueState P t) :=
  rfl

/-- Evaluation lemma for `OnlineArc.runningRisk`. -/
@[simp] theorem OnlineArc.runningRisk_apply {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    arc.runningRisk P = ∫ t in (0 : ℝ)..h, m.runningPenalty (arc.z t) (arc.tissueState P t) :=
  rfl

/-- Nonnegativity of `OnlineArc.runningRisk`. -/
theorem OnlineArc.runningRisk_nonneg {z0 h : ℝ} (arc : OnlineArc m z0 h)
    (P : EuclideanSpace ℝ (Fin m.n)) : 0 ≤ arc.runningRisk P := by
  rw [OnlineArc.runningRisk_def]
  exact intervalIntegral.integral_nonneg arc.hh_nonneg fun t _ => m.runningPenalty_nonneg _ _

/-- Total risk `∫₀ᵀ ∑_i φ_i(S_i(t)) dt + Ψ(P(T))` along `c : OnlineControl m z0` (`eq:W-def`). -/
noncomputable def OnlineControl.totalRisk {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  (∫ t in (0 : ℝ)..c.horizon, m.runningPenalty (c.z t) (c.tissueState P t)) +
    m.psi (c.tissueState P c.horizon)

/-- Definitional equality for `OnlineControl.totalRisk`. -/
theorem OnlineControl.totalRisk_def {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    c.totalRisk P = (∫ t in (0 : ℝ)..c.horizon, m.runningPenalty (c.z t) (c.tissueState P t)) +
      m.psi (c.tissueState P c.horizon) := by rfl

/-- Evaluation lemma for `OnlineControl.totalRisk`. -/
@[simp] theorem OnlineControl.totalRisk_apply {z0 : ℝ} (c : OnlineControl m z0)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    c.totalRisk P = (∫ t in (0 : ℝ)..c.horizon, m.runningPenalty (c.z t) (c.tissueState P t)) +
      m.psi (c.tissueState P c.horizon) := by rfl

/-- Nonnegativity of `OnlineControl.totalRisk` on `ODE.nonnegOrthant`. -/
theorem OnlineControl.totalRisk_nonneg {z0 : ℝ} (c : OnlineControl m z0)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    0 ≤ c.totalRisk P := by
  rw [OnlineControl.totalRisk_def]
  exact add_nonneg
    (intervalIntegral.integral_nonneg c.hhorizon fun _ _ => m.runningPenalty_nonneg _ _)
    (m.hpsi_nonneg _ (c.tissueState_mem_nonnegOrthant hP (Set.right_mem_Icc.mpr c.hhorizon)))

/-- Stage integral decomposition at `λ = 1` vs `λ = 0` for `OnlineArc`. -/
theorem OnlineArc.stageIntegral_one {z0 h : ℝ} [Finite G] [MeasurableSingletonClass G]
    (arc : OnlineArc m z0 h) (P : EuclideanSpace ℝ (Fin m.n)) :
    (∫ t in (0 : ℝ)..h, onlineStageCost m 1 (arc.z t) (arc.tissueState P t) (arc.g t)) =
      h + arc.runningRisk P := by
  have hcon : (fun t => onlineStageCost m 1 (arc.z t) (arc.tissueState P t) (arc.g t)) =
      fun t => 1 + m.runningPenalty (arc.z t) (arc.tissueState P t) :=
    funext fun _ => by simp
  rw [hcon, intervalIntegral.integral_add intervalIntegrable_const
    (arc.runningPenalty_intervalIntegrable P), intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one, OnlineArc.runningRisk_def]

/-- Scalarized cost identity `c.cost lam P = c.horizon + lam * c.totalRisk P`. -/
theorem OnlineControl.cost_eq_horizon_add_lam_totalRisk {z0 : ℝ} [Finite G]
    [MeasurableSingletonClass G] (c : OnlineControl m z0) (lam : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    c.cost lam P = c.horizon + lam * c.totalRisk P := by
  have hcon : (fun t => onlineStageCost m lam (c.z t) (c.tissueState P t) (c.g t)) =
      fun t => 1 + lam * m.runningPenalty (c.z t) (c.tissueState P t) :=
    funext fun _ => by simp
  rw [OnlineControl.cost_apply, hcon, intervalIntegral.integral_add intervalIntegrable_const
    ((c.runningPenalty_intervalIntegrable P).const_mul lam), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_one, intervalIntegral.integral_const_mul,
    OnlineControl.totalRisk_def]
  ring

/-- Risk decomposition across truncation at `h ∈ [0, c.horizon]` (`thm:dpp-cap`). -/
theorem OnlineControl.totalRisk_split {z0 : ℝ} [Finite G] [MeasurableSingletonClass G]
    (c : OnlineControl m z0) (P : EuclideanSpace ℝ (Fin m.n)) (h : ℝ) (hh : 0 ≤ h)
    (hc : h ≤ c.horizon) :
    c.totalRisk P =
      (c.toArc h hh hc).runningRisk P + (c.tail h hh hc).totalRisk (c.tissueState P h) := by
  have h1 := c.cost_split 1 P h hh hc
  rw [c.cost_eq_horizon_add_lam_totalRisk 1 P, one_mul,
    (c.tail h hh hc).cost_eq_horizon_add_lam_totalRisk 1 (c.tissueState P h), one_mul,
    OnlineControl.tail_horizon] at h1
  have ha := (c.toArc h hh hc).stageIntegral_one P
  simp only [OnlineControl.toArc_z, OnlineControl.toArc_tissueState, OnlineControl.toArc_g] at ha
  linarith

/-- Risk decomposition across concatenation `arc.concat tail` (`thm:dpp-cap`). -/
theorem OnlineArc.concat_totalRisk {z0 h : ℝ} [Finite G] [MeasurableSingletonClass G]
    (arc : OnlineArc m z0 h) (tail : OnlineControl m (arc.z h))
    (P : EuclideanSpace ℝ (Fin m.n)) :
    (arc.concat tail).totalRisk P = arc.runningRisk P + tail.totalRisk (arc.tissueState P h) := by
  have h1 := arc.concat_cost tail 1 P
  rw [(arc.concat tail).cost_eq_horizon_add_lam_totalRisk 1 P, one_mul,
    arc.concat_horizon, arc.stageIntegral_one P,
    tail.cost_eq_horizon_add_lam_totalRisk 1 (arc.tissueState P h), one_mul] at h1
  linarith

/-- Risk-capped online value function `W(z, P, r) ∈ EReal` (`eq:W-def`), with `W = ⊤` (`+∞`)
whenever `r < 0` or no admissible control meets the risk cap `r`. -/
noncomputable def cappedOnlineValue (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (r : ℝ) : EReal :=
  sInf {v : EReal | 0 ≤ r ∧ ∃ c : OnlineControl m z, c.totalRisk P ≤ r ∧ v = (c.horizon : EReal)}

/-- Definitional equality for `cappedOnlineValue`. -/
theorem cappedOnlineValue_def (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (r : ℝ) :
    cappedOnlineValue m z P r = sInf {v : EReal | 0 ≤ r ∧
      ∃ c : OnlineControl m z, c.totalRisk P ≤ r ∧ v = (c.horizon : EReal)} := by rfl

/-- Convention `W(z, P, r) = ⊤` whenever `r < 0` (`thm:dpp-cap`). -/
theorem cappedOnlineValue_of_neg (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) {r : ℝ} (hr : r < 0) :
    cappedOnlineValue m z P r = ⊤ := by
  rw [cappedOnlineValue_def, show {v : EReal | 0 ≤ r ∧
      ∃ c : OnlineControl m z, c.totalRisk P ≤ r ∧ v = (c.horizon : EReal)} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => absurd h.1 (not_le.mpr hr), sInf_empty]

/-- On `ODE.nonnegOrthant`, `0 ≤ r` is automatic from `c.totalRisk P ≤ r` (`eq:W-def`). -/
theorem cappedOnlineValue_eq_sInf (m : DecompressionModel G) (z : ℝ)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) (r : ℝ) :
    cappedOnlineValue m z P r =
      sInf {v : EReal | ∃ c : OnlineControl m z, c.totalRisk P ≤ r ∧ v = (c.horizon : EReal)} := by
  rw [cappedOnlineValue_def]
  congr 1; ext v
  exact ⟨fun h => h.2, fun ⟨c, hcr, hv⟩ => ⟨(c.totalRisk_nonneg hP).trans hcr, c, hcr, hv⟩⟩

/-- Nonnegativity `(0 : EReal) ≤ W(z, P, r)`. -/
theorem cappedOnlineValue_nonneg (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (r : ℝ) :
    (0 : EReal) ≤ cappedOnlineValue m z P r := by
  rw [cappedOnlineValue_def]
  exact le_sInf fun _ ⟨_, c, _, hv⟩ => hv ▸ EReal.coe_nonneg.mpr c.hhorizon

/-- Upper bound `W(z, P, r) ≤ c.horizon` for any cap-feasible control `c` (`0 ≤ r`). -/
theorem cappedOnlineValue_le_of_control {m : DecompressionModel G} {z r : ℝ} (hr : 0 ≤ r)
    {P : EuclideanSpace ℝ (Fin m.n)} (c : OnlineControl m z) (hc : c.totalRisk P ≤ r) :
    cappedOnlineValue m z P r ≤ (c.horizon : EReal) := by
  rw [cappedOnlineValue_def]
  exact sInf_le ⟨hr, c, hc, rfl⟩

/-- Terminal boundary condition `W(0, P, r) = if Ψ(P) ≤ r then 0 else ⊤` for `0 ≤ r`
(`thm:dpp-cap`). -/
theorem cappedOnlineValue_zero (m : DecompressionModel G) (P : EuclideanSpace ℝ (Fin m.n))
    {r : ℝ} (hr : 0 ≤ r) :
    cappedOnlineValue m 0 P r = if m.psi P ≤ r then 0 else ⊤ := by
  obtain ⟨c0⟩ := exists_onlineControl_zero m
  have hc_eq : ∀ c : OnlineControl m 0, c.horizon = 0 ∧ c.totalRisk P = m.psi P := fun c => by
    have h0 := c.horizon_eq_zero_iff.mpr rfl
    refine ⟨h0, ?_⟩
    rw [OnlineControl.totalRisk_apply, h0, intervalIntegral.integral_same, zero_add,
      c.tissueState_zero]
  split_ifs with hpsi
  · exact le_antisymm
      ((cappedOnlineValue_le_of_control hr c0 ((hc_eq c0).2.trans_le hpsi)).trans_eq
        (by rw [(hc_eq c0).1, EReal.coe_zero]))
      (cappedOnlineValue_nonneg m 0 P r)
  · rw [cappedOnlineValue_def, show {v : EReal | 0 ≤ r ∧
        ∃ c : OnlineControl m 0, c.totalRisk P ≤ r ∧ v = (c.horizon : EReal)} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, c, hcr, _⟩ => hpsi ((hc_eq c).2 ▸ hcr),
      sInf_empty]

/-- `W(z, P, r)` is nonincreasing (`Antitone`) in the remaining risk budget `r` (`thm:dpp-cap`). -/
theorem antitone_cappedOnlineValue (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : Antitone (cappedOnlineValue m z P) := fun r₁ r₂ hr => by
  rw [cappedOnlineValue_def, cappedOnlineValue_def]
  exact sInf_le_sInf fun _ ⟨hr1, c, hcr, hv⟩ => ⟨hr1.trans hr, c, hcr.trans hr, hv⟩

/-- **Dynamic programming principle for the risk-capped value (`thm:dpp-cap`, `eq:dpp-cap`)**:
for `(z, P) ∈ [0, Z_max] × ℝ_+^n`, `h ∈ [0, z / ż_max]`, and any budget `r ∈ ℝ`,
`W(z, P, r) = inf_{(u, g)} { h + W(z(h), P(h), r - R_h(z, P, u, g)) }`. -/
theorem cappedOnlineValue_dpp [Finite G] [MeasurableSingletonClass G] (m : DecompressionModel G)
    {z h : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ m.zMax) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) (hh0 : 0 ≤ h) (hh_le : h ≤ z / m.zDotMax) (r : ℝ) :
    cappedOnlineValue m z P r = sInf {v : EReal | ∃ arc : OnlineArc m z h,
      v = (h : EReal) +
        cappedOnlineValue m (arc.z h) (arc.tissueState P h) (r - arc.runningRisk P)} := by
  let _ := hz0; let _ := hzM
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨arc, rfl⟩
    let S_tail : Set EReal := {u : EReal | 0 ≤ r - arc.runningRisk P ∧
      ∃ tail : OnlineControl m (arc.z h),
        tail.totalRisk (arc.tissueState P h) ≤ r - arc.runningRisk P ∧
        u = (tail.horizon : EReal)}
    have hmem_le : ∀ u ∈ S_tail, cappedOnlineValue m z P r ≤ (h : EReal) + u := by
      rintro _ ⟨hr_rem, tail, htail_r, rfl⟩
      have hr0 : 0 ≤ r := by linarith [arc.runningRisk_nonneg P, hr_rem]
      have hcat_r : (arc.concat tail).totalRisk P ≤ r := by
        rw [arc.concat_totalRisk tail P]; linarith
      refine (cappedOnlineValue_le_of_control hr0 (arc.concat tail) hcat_r).trans_eq ?_
      rw [arc.concat_horizon, EReal.coe_add]
    change cappedOnlineValue m z P r ≤ (h : EReal) + sInf S_tail
    rcases eq_or_ne (sInf S_tail) ⊤ with htop | hne_top
    · rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot h)]; exact le_top
    · have hnn_tail : (0 : EReal) ≤ sInf S_tail :=
        le_sInf fun _ ⟨_, tail, _, hu⟩ => hu ▸ EReal.coe_nonneg.mpr tail.hhorizon
      have hne_bot : sInf S_tail ≠ ⊥ := fun hb => by
        rw [hb] at hnn_tail; exact not_le_of_gt EReal.bot_lt_zero hnn_tail
      lift sInf S_tail to ℝ using ⟨hne_top, hne_bot⟩ with w hw
      rcases eq_or_ne (cappedOnlineValue m z P r) ⊤ with hW_top | hW_fin
      · exfalso
        have hlt_w : (w : EReal) < ((w + 1 : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (lt_add_one w)
        rw [hw] at hlt_w
        obtain ⟨u, huS, hu_lt⟩ := sInf_lt_iff.mp hlt_w
        have hle := hmem_le u huS
        rw [hW_top] at hle
        have hfin : (h : EReal) + u < ⊤ :=
          (add_le_add le_rfl hu_lt.le).trans_lt
            (by rw [← EReal.coe_add]; exact EReal.coe_lt_top _)
        exact not_lt_of_ge hle hfin
      · have hW_nb : cappedOnlineValue m z P r ≠ ⊥ := fun hb => by
          have := cappedOnlineValue_nonneg m z P r
          rw [hb] at this; exact not_le_of_gt EReal.bot_lt_zero this
        lift cappedOnlineValue m z P r to ℝ using ⟨hW_fin, hW_nb⟩ with v₀ hv₀
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt_w : (w : EReal) < ((w + ε : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right w hε)
        rw [hw] at hlt_w
        obtain ⟨u, huS, hu_lt⟩ := sInf_lt_iff.mp hlt_w
        have hle := (hmem_le u huS).trans (add_le_add le_rfl hu_lt.le)
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        linarith
  · rintro _ ⟨_, c, hcr, rfl⟩
    have hc_hor : h ≤ c.horizon := hh_le.trans c.horizon_ge_transit
    let arc := c.toArc h hh0 hc_hor
    let tail := c.tail h hh0 hc_hor
    have hsplit := c.totalRisk_split P h hh0 hc_hor
    have hP_h : arc.tissueState P h ∈ ODE.nonnegOrthant (Fin m.n) :=
      arc.tissueState_mem_nonnegOrthant hP ⟨hh0, le_rfl⟩
    have htail_r : tail.totalRisk (arc.tissueState P h) ≤ r - arc.runningRisk P := by
      dsimp only [arc]; rw [OnlineControl.toArc_tissueState]; linarith
    have hr_rem : 0 ≤ r - arc.runningRisk P := (tail.totalRisk_nonneg hP_h).trans htail_r
    have htail_le : cappedOnlineValue m (arc.z h) (arc.tissueState P h) (r - arc.runningRisk P) ≤
        (tail.horizon : EReal) := by
      dsimp only [arc]; rw [OnlineControl.toArc_z]
      exact cappedOnlineValue_le_of_control hr_rem tail (by simpa [arc] using htail_r)
    have hdpp_le : sInf {v : EReal | ∃ a : OnlineArc m z h,
        v = (h : EReal) +
          cappedOnlineValue m (a.z h) (a.tissueState P h) (r - a.runningRisk P)} ≤
        (h : EReal) +
          cappedOnlineValue m (arc.z h) (arc.tissueState P h) (r - arc.runningRisk P) :=
      sInf_le ⟨arc, rfl⟩
    refine hdpp_le.trans ((add_le_add le_rfl htail_le).trans_eq ?_)
    rw [← EReal.coe_add, OnlineControl.tail_horizon, add_sub_cancel]

end RiskDefs

/-! ## Interior-Budget Discontinuity Without Risk Repair (`rem:cap-repair`) -/

/-- Piecewise-linear terminal risk `f(x) = min(x / 2, 1 / 2) + max(0, x - 2)` having a flat shelf
`f(x) = 1 / 2` on `[1, 2]` (`rem:cap-repair`). -/
@[expose] noncomputable def capShelfPsi (x : ℝ) : ℝ := min (x / 2) (1 / 2) + max 0 (x - 2)

/-- Global `(3 / 2)`-Lipschitz continuity of `capShelfPsi`. -/
theorem capShelfPsi_lip : LipschitzWith (3 / 2 : ℝ≥0) capShelfPsi := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
  dsimp only [capShelfPsi]
  have h1 : |min (x / 2) (1 / 2) - min (y / 2) (1 / 2)| ≤ |x - y| / 2 := by
    rcases min_cases (x / 2) (1 / 2) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      rcases min_cases (y / 2) (1 / 2) with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      (rw [hx, hy, abs_le]; constructor <;>
        linarith [le_abs_self (x - y), neg_le_abs (x - y)])
  have h2 : |max 0 (x - 2) - max 0 (y - 2)| ≤ |x - y| :=
    (abs_max_sub_max_le_max 0 (x - 2) 0 (y - 2)).trans_eq (by simp)
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

/-- Single-gas (`Unit`), 1-compartment model on which `W(1, P₀, r)` is finite for all
`r ∈ [1 / 4, 1]` yet jumps discontinuously at the interior budget `r = 1 / 2 ∈ (0, 1)` because
local risk repair fails across the flat shelf `[1, 2]` (`rem:cap-repair`). -/
@[expose, reducible] noncomputable def capRepairCounterModel : DecompressionModel Unit where
  pSurf := 1
  hpSurf := zero_lt_one
  gamma := 1
  hgamma := zero_lt_one
  w := 1 / 2
  hw_pos := by norm_num
  hw_lt := by norm_num
  zMax := 2
  hzMax := by norm_num
  fO2 := fun _ => 1
  fN2 := fun _ => 0
  fHe := fun _ => 0
  hfO2_nonneg := fun _ => zero_le_one
  hfN2_nonneg := fun _ => le_rfl
  hfHe_nonneg := fun _ => le_rfl
  hfrac_sum := fun _ => by norm_num
  pMin := 1 / 4
  pMax := 3
  hpMin := by norm_num
  hpMin_le := by norm_num
  eta := 0
  heta := ⟨le_rfl, zero_le_one⟩
  endMax := 2
  hendMax := ⟨by norm_num, le_rfl⟩
  hfeasible_nonempty := fun z hz => ⟨(), by linarith [hz.1], by linarith [hz.2], by norm_num⟩
  n := 1
  tau := fun _ => 1
  htau_pos := fun _ => zero_lt_one
  a := fun _ => 3
  b := fun _ => 1
  ha_pos := fun _ => by norm_num
  hb_pos := fun _ => zero_lt_one
  hb_le := fun _ => le_rfl
  pInit := WithLp.toLp 2 (fun _ => 4)
  hpInit_nonneg := fun _ => by norm_num
  zStart := 1
  hzStart := ⟨zero_le_one, by norm_num⟩
  zExit := 1
  hzExit_pos := zero_lt_one
  hzExit_le := by norm_num
  zDotMax := 1
  hzDotMax := zero_lt_one
  phi := fun _ s => s
  hphi_nonneg := fun _ _ hs => hs
  hphi_convex := fun _ => convexOn_id (convex_Ici 0)
  hphi_mono := fun _ _ _ _ _ h => h
  hphi_lip := fun _ => LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  hphi_zero := fun _ => rfl
  psi := fun P => capShelfPsi (P 0)
  hpsi_nonneg := fun P hP => by
    have h0 : 0 ≤ P 0 := hP 0
    exact add_nonneg (le_min (by linarith) (by norm_num)) (le_max_left _ _)
  hpsi_cont := (capShelfPsi_lip.continuous.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
    ).continuousOn
  hpsi_lip := by
    have hlip : LipschitzWith (3 / 2 : ℝ≥0)
        (fun P : EuclideanSpace ℝ (Fin 1) => capShelfPsi (P 0)) :=
      LipschitzWith.of_dist_le_mul fun P Q => by
        have h1 := capShelfPsi_lip.dist_le_mul (P 0) (Q 0)
        rw [Real.dist_eq, dist_eq_norm] at h1 ⊢
        have h2 : |P 0 - Q 0| ≤ ‖P - Q‖ := by
          have hsq : (P 0 - Q 0) ^ 2 ≤ ‖P - Q‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
          exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))
    exact hlip.locallyLipschitz.locallyLipschitzOn
  hpsi_mono := fun P Q _ hPQ =>
    add_le_add (min_le_min_right _ (by linarith [hPQ 0]))
      (max_le_max_left 0 (by linarith [hPQ 0]))

/-- Reference state `P₀ = (4)` for `capRepairCounterModel`. -/
@[expose, reducible] noncomputable def capRepairCounterP0 :
    EuclideanSpace ℝ (Fin capRepairCounterModel.n) :=
  WithLp.toLp 2 (fun _ => 4)

private lemma capRepair_tissue_and_running {z0 : ℝ} (c : OnlineControl capRepairCounterModel z0) :
    (∀ t, c.tissueState capRepairCounterP0 t 0 = Real.exp (-Real.log 2 * t) * 4) ∧
    (∫ t in (0 : ℝ)..c.horizon, capRepairCounterModel.runningPenalty (c.z t)
      (c.tissueState capRepairCounterP0 t)) = 0 := by
  have hts : ∀ t, c.tissueState capRepairCounterP0 t 0 = Real.exp (-Real.log 2 * t) * 4 := fun t =>
    by
      have hdrv : c.drivingInput = fun _ => 0 := funext fun s => by
        rw [c.drivingInput_def]
        change (0 + 0) * (1 + 1 * c.z s - 1 / 2) = 0; ring
      have hk : capRepairCounterModel.rateConst 0 = Real.log 2 := by
        change Real.log 2 / 1 = Real.log 2; ring
      rw [OnlineControl.tissueState_apply, cv_tissueCoord_val, hdrv, hk]
      have hp0 : capRepairCounterP0 0 = 4 := rfl
      rw [hp0]; simp
  refine ⟨hts, ?_⟩
  have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) c.horizon,
      capRepairCounterModel.runningPenalty (c.z t) (c.tissueState capRepairCounterP0 t) = 0 :=
    fun t ht => by
      have ht' : t ∈ Set.Icc 0 c.horizon := Set.uIcc_of_le c.hhorizon ▸ ht
      rw [cv_runningPenalty_val, Fin.sum_univ_one]
      change max 0 ((c.tissueState capRepairCounterP0 t 0 -
        capRepairCounterModel.ceiling 0 (c.z t)) /
        capRepairCounterModel.ceiling 0 (c.z t)) = 0
      rw [hts t]
      have hexp_le : Real.exp (-Real.log 2 * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.log_pos one_lt_two, ht'.1])
      have hceil : 4 ≤ capRepairCounterModel.ceiling 0 (c.z t) := by
        have hznn := (c.hz_range t ht').1
        change (4 : ℝ) ≤ 3 + 1 * (1 + 1 * c.z t); linarith
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [Real.exp_pos (-Real.log 2 * t)]) (by linarith))
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- At `r = 1 / 2`, no-hold ascent from `z = 1` meets the cap with exact optimal time
`W(1, P₀, 1 / 2) = 1` (`rem:cap-repair`). -/
theorem cappedOnlineValue_capRepair_at_half :
    cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 (1 / 2) = (1 : EReal) := by
  obtain ⟨c0, hc0_hor, _⟩ := exists_noHold_onlineControl capRepairCounterModel
    (z0 := (1 : ℝ)) ⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩
  have hc0_T : c0.horizon = 1 := by rw [hc0_hor]; change (1 : ℝ) / 1 = 1; norm_num
  obtain ⟨hts, hrun0⟩ := capRepair_tissue_and_running c0
  have hc0_risk : c0.totalRisk capRepairCounterP0 ≤ 1 / 2 := by
    rw [OnlineControl.totalRisk_apply, hrun0, zero_add]
    change capShelfPsi (c0.tissueState capRepairCounterP0 c0.horizon 0) ≤ 1 / 2
    rw [hts c0.horizon, hc0_T]
    have he1 : Real.exp (-Real.log 2 * 1) * 4 = 2 := by
      rw [mul_one, Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
    rw [he1]; dsimp [capShelfPsi]; norm_num
  refine le_antisymm
    ((cappedOnlineValue_le_of_control (by norm_num) c0 hc0_risk).trans_eq (by rw [hc0_T]; rfl)) ?_
  rw [cappedOnlineValue_def]
  refine le_sInf ?_
  rintro _ ⟨_, c, _, rfl⟩
  have hge : (1 : ℝ) ≤ c.horizon := by
    have := c.horizon_ge_transit; change (1 : ℝ) / 1 ≤ c.horizon at this; linarith
  exact EReal.coe_le_coe_iff.mpr hge

/-- For every interior budget `r ∈ [1 / 4, 1 / 2)`, `W(1, P₀, r)` is finite (`≤ 3`) and satisfies
`2 ≤ W(1, P₀, r)` (`rem:cap-repair`). -/
theorem cappedOnlineValue_capRepair_below_half {r : ℝ} (hr_lo : 1 / 4 ≤ r) (hr_hi : r < 1 / 2) :
    (2 : EReal) ≤ cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r ∧
    cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r ≤ (3 : EReal) := by
  refine ⟨?_, ?_⟩
  · rw [cappedOnlineValue_def]
    refine le_sInf ?_
    rintro _ ⟨_, c, hcr, rfl⟩
    obtain ⟨hts, hrun0⟩ := capRepair_tissue_and_running c
    rw [OnlineControl.totalRisk_apply, hrun0, zero_add] at hcr
    change capShelfPsi (c.tissueState capRepairCounterP0 c.horizon 0) ≤ r at hcr
    rw [hts c.horizon] at hcr
    have hlt1 : Real.exp (-Real.log 2 * c.horizon) * 4 < 1 := by
      by_contra hge1; push Not at hge1
      have hge_half : (1 / 2 : ℝ) ≤ capShelfPsi (Real.exp (-Real.log 2 * c.horizon) * 4) := by
        dsimp [capShelfPsi]
        have h1 : (1 / 2 : ℝ) ≤ min (Real.exp (-Real.log 2 * c.horizon) * 4 / 2) (1 / 2) :=
          le_min (by linarith) le_rfl
        have h2 : (0 : ℝ) ≤ max 0 (Real.exp (-Real.log 2 * c.horizon) * 4 - 2) := le_max_left _ _
        linarith
      linarith
    have hexp_lt : Real.exp (-Real.log 2 * c.horizon) < Real.exp (-Real.log 2 * 2) := by
      have he2 : Real.exp (-Real.log 2 * 2) = 1 / 4 := by
        rw [show -Real.log 2 * 2 = -Real.log 4 by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow]; norm_num; ring,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
      linarith
    have hT_gt : 2 < c.horizon := by
      have := Real.exp_lt_exp.mp hexp_lt
      nlinarith [Real.log_pos one_lt_two]
    exact EReal.coe_le_coe_iff.mpr hT_gt.le
  · let arcHold : OnlineArc capRepairCounterModel 1 2 :=
      { hh_nonneg := by norm_num,
        z := fun _ => 1,
        hz_ac := (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval,
        hz_range := fun _ _ => ⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩,
        hz_start := rfl,
        hz_first_hit := fun _ _ => zero_lt_one,
        hz_rate := Eventually.of_forall fun t =>
          ⟨(hasDerivAt_const t (1 : ℝ)).deriv.symm ▸ hasDerivAt_const t (1 : ℝ),
            (hasDerivAt_const t (1 : ℝ)).deriv ▸ Or.inl rfl⟩,
        hz_exit := Eventually.of_forall fun _ _ hlt => absurd hlt (lt_irrefl (1 : ℝ)),
        g := fun _ => (),
        hg_meas := measurable_const,
        hg_feas := Eventually.of_forall fun _ =>
          ⟨by change (1 / 4 : ℝ) ≤ 1 * (1 + 1 * 1 - 1 / 2); norm_num,
           by change (1 : ℝ) * (1 + 1 * 1 - 1 / 2) ≤ 3; norm_num,
           by change ((0 + 0 * 1) / (79 / 100 : ℝ) * (1 + 1 * 1 - 1 / 2) + 1 / 2 - 1) / 1 ≤ 2
              norm_num⟩ }
    obtain ⟨tailAsc, htail_hor, _⟩ := exists_noHold_onlineControl capRepairCounterModel
      (z0 := (1 : ℝ)) ⟨zero_le_one, by change (1 : ℝ) ≤ 2; norm_num⟩
    let cHold := arcHold.concat tailAsc
    have hc_hor : cHold.horizon = 3 := by
      rw [arcHold.concat_horizon, htail_hor]; change (2 : ℝ) + 1 / 1 = 3; norm_num
    obtain ⟨hts, hrun0⟩ := capRepair_tissue_and_running cHold
    have hcr : cHold.totalRisk capRepairCounterP0 ≤ r := by
      rw [OnlineControl.totalRisk_apply, hrun0, zero_add]
      change capShelfPsi (cHold.tissueState capRepairCounterP0 cHold.horizon 0) ≤ r
      rw [hts cHold.horizon, hc_hor]
      have hexp3 : Real.exp (-Real.log 2 * 3) * 4 = 1 / 2 := by
        rw [show -Real.log 2 * 3 = -Real.log 8 by
            have : (8 : ℝ) = 2 ^ 3 := by norm_num
            rw [this, Real.log_pow]; norm_num; ring,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
        norm_num
      rw [hexp3]
      have hpsi : capShelfPsi (1 / 2) = 1 / 4 := by dsimp [capShelfPsi]; norm_num
      linarith
    exact (cappedOnlineValue_le_of_control (by linarith) cHold hcr).trans_eq (by rw [hc_hor]; rfl)

/-- Real-valued capped value `(W(1, P₀, r)).toReal` is finite throughout `[1 / 4, 1]` yet is
discontinuous (and not locally Lipschitz) at the interior budget `r = 1 / 2 ∈ (0, 1)`
(`rem:cap-repair`). -/
theorem not_continuousAt_cappedOnlineValue_interior :
    (∀ r ∈ Set.Icc (1 / 4 : ℝ) 1,
      cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r ≠ ⊤ ∧
      cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r ≠ ⊥) ∧
    ¬ ContinuousAt
      (fun r : ℝ => (cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r).toReal)
      (1 / 2) := by
  refine ⟨fun r hr => ?_, fun hc => ?_⟩
  · have hnb : cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r ≠ ⊥ := fun hb => by
      have := cappedOnlineValue_nonneg capRepairCounterModel 1 capRepairCounterP0 r
      rw [hb] at this; exact not_le_of_gt EReal.bot_lt_zero this
    have hle3 : cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 r ≤ (3 : EReal) :=
      (antitone_cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 hr.1).trans
        (cappedOnlineValue_capRepair_below_half le_rfl (by norm_num)).2
    exact ⟨ne_of_lt (hle3.trans_lt (EReal.coe_lt_top 3)), hnb⟩
  · let rSeq : ℕ → ℝ := fun k => 1 / 2 - 1 / (4 * ((k : ℝ) + 2))
    have hr_mem : ∀ k, 1 / 4 ≤ rSeq k ∧ rSeq k < 1 / 2 := fun k => by
      have hpos : 0 < 1 / (4 * ((k : ℝ) + 2)) := by positivity
      have hle : (1 : ℝ) / (4 * ((k : ℝ) + 2)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨by dsimp [rSeq]; linarith, by dsimp [rSeq]; linarith⟩
    have hr_val_ge : ∀ k,
        2 ≤ (cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 (rSeq k)).toReal :=
      fun k => by
        obtain ⟨hlo, hhi⟩ := cappedOnlineValue_capRepair_below_half (hr_mem k).1 (hr_mem k).2
        have hnt : cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 (rSeq k) ≠ ⊤ :=
          ne_of_lt (hhi.trans_lt (EReal.coe_lt_top 3))
        have hnb : cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 (rSeq k) ≠ ⊥ :=
          ne_of_gt (EReal.bot_lt_coe 2 |>.trans_le hlo)
        lift cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 (rSeq k) to ℝ
          using ⟨hnt, hnb⟩ with w
        simpa using EReal.coe_le_coe_iff.mp hlo
    have hr_tend : Tendsto rSeq atTop (𝓝 (1 / 2 : ℝ)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (4 * ((k : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa only [rSeq, sub_zero] using tendsto_const_nhds.sub h0
    have hge2 : 2 ≤
        (cappedOnlineValue capRepairCounterModel 1 capRepairCounterP0 (1 / 2)).toReal :=
      ge_of_tendsto (hc.tendsto.comp hr_tend) (Eventually.of_forall hr_val_ge)
    rw [cappedOnlineValue_capRepair_at_half, EReal.toReal_one] at hge2
    linarith

end

end Papers.arxiv_2510_17551
