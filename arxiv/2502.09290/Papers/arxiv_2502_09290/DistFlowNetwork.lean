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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearized DistFlow Distribution Network and Modified IEEE 33-Bus Topology

Formalization of the linearized distribution network model (Section 3.2, `eq16`–`eq22`) and the
modified IEEE 33-bus radial test feeder (Section 6, `fig:IEEE33bus`) from Canchen Jiang, Ariel
Liebman, Bo Jie, and Hao Wang, *Dynamic Rolling Horizon Optimization for Network-Constrained V2X
Value Stacking of Electric Vehicles Under Uncertainties* (`arXiv:2502.09290v2`).

## Main declarations

- **Feeder Parameters, Variables, and Linearized DistFlow Constraints**:
  - `Papers.arxiv_2502_09290.FeederParams`, `Papers.arxiv_2502_09290.IsPhysicalFeederParams`:
    branch impedances, reactive loads, active/reactive power limits, bus voltage limits, and
    substation reference voltages.
  - `Papers.arxiv_2502_09290.FeederVars`, `Papers.arxiv_2502_09290.IsDistFlowFeeder`,
    `Papers.arxiv_2502_09290.IsSubstationAnchored`: branch active/reactive flows, bus voltages, and
    linearized DistFlow balance and bound constraints (`eq16`, `eq18`, `eq19`, `eq20`, `eq21`,
    `eq22`).
- **Telescoped DistFlow Identities and Voltage Theorems**:
  - `Papers.arxiv_2502_09290.pFlow_eq_add_sum`, `Papers.arxiv_2502_09290.pFlow_last_eq`,
    `Papers.arxiv_2502_09290.qFlow_eq_sub_sum`: exact telescoped branch active and reactive power
    flow sums.
  - `Papers.arxiv_2502_09290.voltage_eq_sub_sum`: exact telescoped linearized voltage drop from
    the substation.
  - `Papers.arxiv_2502_09290.voltage_antitone_of_le_pRcEx`: voltage antitone comparison under
    increased community net active power export `pRcEx`.
  - `Papers.arxiv_2502_09290.exists_voltage_violation_witness`: explicit feasible-flow witness
    violating the `[0.95, 1.05]` pu nominal voltage bounds.
- **Modified IEEE 33-Bus Radial Network (`fig:IEEE33bus`)**:
  - `Papers.arxiv_2502_09290.ieee33Parent`, `Papers.arxiv_2502_09290.ieee33Graph`,
    `Papers.arxiv_2502_09290.ieee33CommunityBuses`, `Papers.arxiv_2502_09290.ieee33SBaseMVA`,
    `Papers.arxiv_2502_09290.ieee33VBaseKV`, `Papers.arxiv_2502_09290.ieee33ZBaseOhm`.
  - `Papers.arxiv_2502_09290.ieee33Graph_connected`, `Papers.arxiv_2502_09290.ieee33Graph_isTree`,
    `Papers.arxiv_2502_09290.ieee33CommunityBuses_injective`,
    `Papers.arxiv_2502_09290.ieee33ZBaseOhm_pos`.
  - `Papers.arxiv_2502_09290.ieee33Graph_dist_zero_6`,
    `Papers.arxiv_2502_09290.ieee33Graph_dist_zero_13`,
    `Papers.arxiv_2502_09290.ieee33Graph_dist_zero_15`,
    `Papers.arxiv_2502_09290.ieee33Graph_dist_zero_16`,
    `Papers.arxiv_2502_09290.ieee33Graph_dist_zero_23`,
    `Papers.arxiv_2502_09290.ieee33Graph_dist_zero_29`.
  - `Papers.arxiv_2502_09290.exists_feasible_distFlow_33`: concrete non-degenerate feasible
    solution on `I = 33, H = 24` satisfying `[0.95, 1.05]` pu voltage bounds across all buses and
    hours.

## Source correspondence

- `main.tex`, Section 3.2 (lines 356–367), equations `eq16`–`eq22`
  (chain-indexed linearized DistFlow equations).
- `main.tex`, Section 6 (line 552) and `fig:IEEE33bus` (0-based
  vertex `k : Fin 33` corresponds to paper node `k + 1`; the six residential communities at paper
  nodes `{7, 14, 16, 17, 24, 30}` map to `{6, 13, 15, 16, 23, 29}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ## Distribution Feeder Parameters, Variables, and Linearized DistFlow Model -/

/-- Parameters of a radial distribution feeder with `I` branches (`I + 1` buses) over `H` time
slots (`eq16`–`eq22`). -/
@[ext]
structure FeederParams (I H : ℕ) where
  /-- Resistance `R^{i+1}` of branch `i` connecting bus `i` to bus `i + 1`. -/
  branchR : Fin I → ℝ
  /-- Reactance `X^{i+1}` of branch `i` connecting bus `i` to bus `i + 1`. -/
  branchX : Fin I → ℝ
  /-- Reactive load `Q_{\mathrm{Load}}^{i,t}` at node `i` and time slot `t`. -/
  qLoad : Fin I → Fin H → ℝ
  /-- Minimum active power flow limit `\underline{P}_{\mathrm{DN}}^k` at node `k`. -/
  minP : Fin (I + 1) → ℝ
  /-- Maximum active power flow limit `\overline{P}_{\mathrm{DN}}^k` at node `k`. -/
  maxP : Fin (I + 1) → ℝ
  /-- Minimum reactive power flow limit `\underline{Q}_{\mathrm{DN}}^k` at node `k`. -/
  minQ : Fin (I + 1) → ℝ
  /-- Maximum reactive power flow limit `\overline{Q}_{\mathrm{DN}}^k` at node `k`. -/
  maxQ : Fin (I + 1) → ℝ
  /-- Minimum nominal voltage limit `\underline{V}^k` at node `k`. -/
  minV : Fin (I + 1) → ℝ
  /-- Maximum nominal voltage limit `\overline{V}^k` at node `k`. -/
  maxV : Fin (I + 1) → ℝ
  /-- Substation reference voltage `V^{0,t}` at node `0` and time slot `t`. -/
  vSubstation : Fin H → ℝ

/-- Physical consistency assumptions on distribution feeder parameters: nonnegative branch
impedances, consistent flow/voltage limits with positive upper voltage limits, and strictly
positive substation voltages. -/
def IsPhysicalFeederParams {I H : ℕ} (F : FeederParams I H) : Prop :=
  (∀ i : Fin I, 0 ≤ F.branchR i ∧ 0 ≤ F.branchX i) ∧
  (∀ k : Fin (I + 1), F.minP k ≤ F.maxP k ∧ F.minQ k ≤ F.maxQ k ∧
    F.minV k ≤ F.maxV k ∧ 0 < F.maxV k) ∧
  (∀ t : Fin H, 0 < F.vSubstation t)

theorem isPhysicalFeederParams_def {I H : ℕ} (F : FeederParams I H) :
    IsPhysicalFeederParams F =
      ((∀ i : Fin I, 0 ≤ F.branchR i ∧ 0 ≤ F.branchX i) ∧
       (∀ k : Fin (I + 1), F.minP k ≤ F.maxP k ∧ F.minQ k ≤ F.maxQ k ∧
         F.minV k ≤ F.maxV k ∧ 0 < F.maxV k) ∧
       (∀ t : Fin H, 0 < F.vSubstation t)) :=
  rfl

@[simp, grind =]
theorem isPhysicalFeederParams_iff {I H : ℕ} (F : FeederParams I H) :
    IsPhysicalFeederParams F ↔
      (∀ i : Fin I, 0 ≤ F.branchR i ∧ 0 ≤ F.branchX i) ∧
      (∀ k : Fin (I + 1), F.minP k ≤ F.maxP k ∧ F.minQ k ≤ F.maxQ k ∧
        F.minV k ≤ F.maxV k ∧ 0 < F.maxV k) ∧
      (∀ t : Fin H, 0 < F.vSubstation t) :=
  Iff.rfl

/-- Branch resistance is nonnegative for physical feeder parameters. -/
theorem IsPhysicalFeederParams.branchR_nonneg {I H : ℕ} {F : FeederParams I H}
    (hF : IsPhysicalFeederParams F) (i : Fin I) : 0 ≤ F.branchR i :=
  (hF.1 i).1

/-- Branch reactance is nonnegative for physical feeder parameters. -/
theorem IsPhysicalFeederParams.branchX_nonneg {I H : ℕ} {F : FeederParams I H}
    (hF : IsPhysicalFeederParams F) (i : Fin I) : 0 ≤ F.branchX i :=
  (hF.1 i).2

/-- Substation voltage is strictly positive for physical feeder parameters. -/
theorem IsPhysicalFeederParams.vSubstation_pos {I H : ℕ} {F : FeederParams I H}
    (hF : IsPhysicalFeederParams F) (t : Fin H) : 0 < F.vSubstation t :=
  hF.2.2 t

/-- Decision variables of the linearized DistFlow feeder model across `I + 1` nodes and `H` time
slots: active power flows `p^{k,t}`, reactive power flows `q^{k,t}`, and bus voltages
`v^{k,t}`. -/
@[ext]
structure FeederVars (I H : ℕ) where
  /-- Active power flow `p^{k,t}` entering node `k` at time slot `t`. -/
  pFlow : Fin (I + 1) → Fin H → ℝ
  /-- Reactive power flow `q^{k,t}` entering node `k` at time slot `t`. -/
  qFlow : Fin (I + 1) → Fin H → ℝ
  /-- Bus voltage `v^{k,t}` at node `k` and time slot `t`. -/
  voltage : Fin (I + 1) → Fin H → ℝ

/-- Feasibility predicate for the linearized DistFlow equations `eq16`–`eq22`:
active power balance (`eq16`), active flow bounds (`eq18`), reactive power balance (`eq19`),
reactive flow bounds (`eq20`), linearized voltage drop (`eq21`), and voltage bounds (`eq22`). -/
def IsDistFlowFeeder {I H : ℕ} (F : FeederParams I H) (D : FeederVars I H)
    (pRcEx : Fin I → Fin H → ℝ) : Prop :=
  (∀ i : Fin I, ∀ t : Fin H, D.pFlow i.succ t = D.pFlow i.castSucc t + pRcEx i t) ∧
  (∀ k : Fin (I + 1), ∀ t : Fin H, F.minP k ≤ D.pFlow k t ∧ D.pFlow k t ≤ F.maxP k) ∧
  (∀ i : Fin I, ∀ t : Fin H, D.qFlow i.succ t = D.qFlow i.castSucc t - F.qLoad i t) ∧
  (∀ k : Fin (I + 1), ∀ t : Fin H, F.minQ k ≤ D.qFlow k t ∧ D.qFlow k t ≤ F.maxQ k) ∧
  (∀ i : Fin I, ∀ t : Fin H,
    D.voltage i.succ t = D.voltage i.castSucc t -
      (F.branchR i * D.pFlow i.succ t + F.branchX i * D.qFlow i.succ t) / F.vSubstation t) ∧
  (∀ k : Fin (I + 1), ∀ t : Fin H, F.minV k ≤ D.voltage k t ∧ D.voltage k t ≤ F.maxV k)

theorem isDistFlowFeeder_def {I H : ℕ} (F : FeederParams I H) (D : FeederVars I H)
    (pRcEx : Fin I → Fin H → ℝ) :
    IsDistFlowFeeder F D pRcEx =
      ((∀ i : Fin I, ∀ t : Fin H, D.pFlow i.succ t = D.pFlow i.castSucc t + pRcEx i t) ∧
       (∀ k : Fin (I + 1), ∀ t : Fin H, F.minP k ≤ D.pFlow k t ∧ D.pFlow k t ≤ F.maxP k) ∧
       (∀ i : Fin I, ∀ t : Fin H, D.qFlow i.succ t = D.qFlow i.castSucc t - F.qLoad i t) ∧
       (∀ k : Fin (I + 1), ∀ t : Fin H, F.minQ k ≤ D.qFlow k t ∧ D.qFlow k t ≤ F.maxQ k) ∧
       (∀ i : Fin I, ∀ t : Fin H,
         D.voltage i.succ t = D.voltage i.castSucc t -
           (F.branchR i * D.pFlow i.succ t + F.branchX i * D.qFlow i.succ t) /
             F.vSubstation t) ∧
       (∀ k : Fin (I + 1), ∀ t : Fin H, F.minV k ≤ D.voltage k t ∧ D.voltage k t ≤ F.maxV k)) :=
  rfl

@[simp, grind =]
theorem isDistFlowFeeder_iff {I H : ℕ} (F : FeederParams I H) (D : FeederVars I H)
    (pRcEx : Fin I → Fin H → ℝ) :
    IsDistFlowFeeder F D pRcEx ↔
      (∀ i : Fin I, ∀ t : Fin H, D.pFlow i.succ t = D.pFlow i.castSucc t + pRcEx i t) ∧
      (∀ k : Fin (I + 1), ∀ t : Fin H, F.minP k ≤ D.pFlow k t ∧ D.pFlow k t ≤ F.maxP k) ∧
      (∀ i : Fin I, ∀ t : Fin H, D.qFlow i.succ t = D.qFlow i.castSucc t - F.qLoad i t) ∧
      (∀ k : Fin (I + 1), ∀ t : Fin H, F.minQ k ≤ D.qFlow k t ∧ D.qFlow k t ≤ F.maxQ k) ∧
      (∀ i : Fin I, ∀ t : Fin H,
        D.voltage i.succ t = D.voltage i.castSucc t -
          (F.branchR i * D.pFlow i.succ t + F.branchX i * D.qFlow i.succ t) / F.vSubstation t) ∧
      (∀ k : Fin (I + 1), ∀ t : Fin H, F.minV k ≤ D.voltage k t ∧ D.voltage k t ≤ F.maxV k) :=
  Iff.rfl

/-- Active power balance (`eq16`) extracted from `IsDistFlowFeeder`. -/
theorem IsDistFlowFeeder.pFlow_succ {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (i : Fin I) (t : Fin H) :
    D.pFlow i.succ t = D.pFlow i.castSucc t + pRcEx i t :=
  hD.1 i t

/-- Active power flow bounds (`eq18`) extracted from `IsDistFlowFeeder`. -/
theorem IsDistFlowFeeder.pFlow_bounds {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (k : Fin (I + 1)) (t : Fin H) :
    F.minP k ≤ D.pFlow k t ∧ D.pFlow k t ≤ F.maxP k :=
  hD.2.1 k t

/-- Reactive power balance (`eq19`) extracted from `IsDistFlowFeeder`. -/
theorem IsDistFlowFeeder.qFlow_succ {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (i : Fin I) (t : Fin H) :
    D.qFlow i.succ t = D.qFlow i.castSucc t - F.qLoad i t :=
  hD.2.2.1 i t

/-- Reactive power flow bounds (`eq20`) extracted from `IsDistFlowFeeder`. -/
theorem IsDistFlowFeeder.qFlow_bounds {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (k : Fin (I + 1)) (t : Fin H) :
    F.minQ k ≤ D.qFlow k t ∧ D.qFlow k t ≤ F.maxQ k :=
  hD.2.2.2.1 k t

/-- Linearized branch voltage drop (`eq21`) extracted from `IsDistFlowFeeder`. -/
theorem IsDistFlowFeeder.voltage_succ {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (i : Fin I) (t : Fin H) :
    D.voltage i.succ t = D.voltage i.castSucc t -
      (F.branchR i * D.pFlow i.succ t + F.branchX i * D.qFlow i.succ t) / F.vSubstation t :=
  hD.2.2.2.2.1 i t

/-- Bus voltage bounds (`eq22`) extracted from `IsDistFlowFeeder`. -/
theorem IsDistFlowFeeder.voltage_bounds {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (k : Fin (I + 1)) (t : Fin H) :
    F.minV k ≤ D.voltage k t ∧ D.voltage k t ≤ F.maxV k :=
  hD.2.2.2.2.2 k t

/-- Anchoring condition identifying bus `0` voltage with the substation reference voltage
`V^{0,t}` across all time slots. -/
def IsSubstationAnchored {I H : ℕ} (F : FeederParams I H) (D : FeederVars I H) : Prop :=
  ∀ t : Fin H, D.voltage 0 t = F.vSubstation t

theorem isSubstationAnchored_def {I H : ℕ} (F : FeederParams I H) (D : FeederVars I H) :
    IsSubstationAnchored F D = (∀ t : Fin H, D.voltage 0 t = F.vSubstation t) :=
  rfl

@[simp, grind =]
theorem isSubstationAnchored_iff {I H : ℕ} (F : FeederParams I H) (D : FeederVars I H) :
    IsSubstationAnchored F D ↔ ∀ t : Fin H, D.voltage 0 t = F.vSubstation t :=
  Iff.rfl

/-! ## Telescoped DistFlow Identities and Voltage Theorems -/

private lemma sum_filter_lt_succ {I : ℕ} (f : Fin I → ℝ) (i : Fin I) :
    (∑ j : Fin I with j.val < i.succ.val, f j) =
      (∑ j : Fin I with j.val < i.castSucc.val, f j) + f i := by
  have hfilter :
      (Finset.univ.filter fun j : Fin I ↦ j.val < i.succ.val) =
        insert i (Finset.univ.filter fun j : Fin I ↦ j.val < i.castSucc.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin I ↦ j.val < i.castSucc.val) := by
    simp [Fin.val_castSucc]
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Exact telescoped active power flow at bus `k` in terms of substation flow `p^{0,t}` and
upstream residential community active exports `p_{\mathrm{Rc,Ex}}^{j,t}`. -/
theorem pFlow_eq_add_sum {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx)
    (k : Fin (I + 1)) (t : Fin H) :
    D.pFlow k t = D.pFlow 0 t + ∑ j : Fin I with j.val < k.val, pRcEx j t := by
  induction k using Fin.induction with
  | zero =>
    simp
  | succ i ih =>
    rw [hD.pFlow_succ i t, ih, sum_filter_lt_succ (fun j ↦ pRcEx j t) i, add_assoc]

/-- Exact active power balance across the entire feeder at the terminal node `Fin.last I`. -/
theorem pFlow_last_eq {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx) (t : Fin H) :
    D.pFlow (Fin.last I) t = D.pFlow 0 t + ∑ j : Fin I, pRcEx j t := by
  rw [pFlow_eq_add_sum hD (Fin.last I) t]
  have hfilter : (Finset.univ.filter fun j : Fin I ↦ j.val < (Fin.last I).val) = Finset.univ := by
    ext j
    simp
  rw [hfilter]

/-- Exact telescoped reactive power flow at bus `k` in terms of substation reactive flow
`q^{0,t}` and upstream reactive loads `Q_{\mathrm{Load}}^{j,t}`. -/
theorem qFlow_eq_sub_sum {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx)
    (k : Fin (I + 1)) (t : Fin H) :
    D.qFlow k t = D.qFlow 0 t - ∑ j : Fin I with j.val < k.val, F.qLoad j t := by
  induction k using Fin.induction with
  | zero =>
    simp
  | succ i ih =>
    rw [hD.qFlow_succ i t, ih, sum_filter_lt_succ (fun j ↦ F.qLoad j t) i, sub_sub]

/-- Exact telescoped linearized bus voltage at node `k` in terms of node `0` voltage and upstream
branch impedance voltage drops. -/
theorem voltage_eq_sub_sum {I H : ℕ} {F : FeederParams I H} {D : FeederVars I H}
    {pRcEx : Fin I → Fin H → ℝ} (hD : IsDistFlowFeeder F D pRcEx)
    (k : Fin (I + 1)) (t : Fin H) :
    D.voltage k t = D.voltage 0 t -
      (∑ j : Fin I with j.val < k.val,
        (F.branchR j * D.pFlow j.succ t + F.branchX j * D.qFlow j.succ t)) /
        F.vSubstation t := by
  induction k using Fin.induction with
  | zero =>
    simp
  | succ i ih =>
    rw [hD.voltage_succ i t, ih, sum_filter_lt_succ
      (fun j ↦ F.branchR j * D.pFlow j.succ t + F.branchX j * D.qFlow j.succ t) i]
    ring

/-- Under identical feeder parameters, nonnegative branch resistances, positive substation
voltage, and identical substation boundary conditions, increasing community active power export
`pRcEx` does not increase bus voltages anywhere on the feeder. -/
theorem voltage_antitone_of_le_pRcEx {I H : ℕ} {F : FeederParams I H}
    {D₁ D₂ : FeederVars I H} {pRcEx₁ pRcEx₂ : Fin I → Fin H → ℝ}
    (hD₁ : IsDistFlowFeeder F D₁ pRcEx₁) (hD₂ : IsDistFlowFeeder F D₂ pRcEx₂)
    (hR : ∀ i : Fin I, 0 ≤ F.branchR i) {t : Fin H}
    (hV0 : 0 < F.vSubstation t) (hp0 : D₁.pFlow 0 t = D₂.pFlow 0 t)
    (hq0 : D₁.qFlow 0 t = D₂.qFlow 0 t) (hv0 : D₁.voltage 0 t = D₂.voltage 0 t)
    (hEx : ∀ i : Fin I, pRcEx₁ i t ≤ pRcEx₂ i t) (k : Fin (I + 1)) :
    D₂.voltage k t ≤ D₁.voltage k t := by
  have hp_le : ∀ m : Fin (I + 1), D₁.pFlow m t ≤ D₂.pFlow m t := by
    intro m
    rw [pFlow_eq_add_sum hD₁ m t, pFlow_eq_add_sum hD₂ m t, hp0]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hEx j)
  have hq_eq : ∀ m : Fin (I + 1), D₁.qFlow m t = D₂.qFlow m t := by
    intro m
    rw [qFlow_eq_sub_sum hD₁ m t, qFlow_eq_sub_sum hD₂ m t, hq0]
  have hdrop_le :
      (∑ j : Fin I with j.val < k.val,
        (F.branchR j * D₁.pFlow j.succ t + F.branchX j * D₁.qFlow j.succ t)) ≤
      (∑ j : Fin I with j.val < k.val,
        (F.branchR j * D₂.pFlow j.succ t + F.branchX j * D₂.qFlow j.succ t)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hq_eq j.succ]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp_le j.succ) (hR j)) le_rfl
  rw [voltage_eq_sub_sum hD₁ k t, voltage_eq_sub_sum hD₂ k t, hv0]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hdrop_le hV0.le) _

/-- Explicit physical feeder and flow solution where large uncoordinated EV power injection/draw
satisfies all power balance equations (`eq16`, `eq19`, `eq21`) and active/reactive line limits
(`eq18`, `eq20`), yet drives the bus voltage outside `[0.95, 1.05]` pu, violating
`IsDistFlowFeeder` (`eq22`). -/
theorem exists_voltage_violation_witness :
    ∃ (F : FeederParams 1 1) (D : FeederVars 1 1) (pRcEx : Fin 1 → Fin 1 → ℝ),
      IsPhysicalFeederParams F ∧
      IsSubstationAnchored F D ∧
      (∀ k : Fin 2, F.minV k = 0.95 ∧ F.maxV k = 1.05) ∧
      (∀ i : Fin 1, ∀ t : Fin 1, D.pFlow i.succ t = D.pFlow i.castSucc t + pRcEx i t) ∧
      (∀ k : Fin 2, ∀ t : Fin 1, F.minP k ≤ D.pFlow k t ∧ D.pFlow k t ≤ F.maxP k) ∧
      (∀ i : Fin 1, ∀ t : Fin 1, D.qFlow i.succ t = D.qFlow i.castSucc t - F.qLoad i t) ∧
      (∀ k : Fin 2, ∀ t : Fin 1, F.minQ k ≤ D.qFlow k t ∧ D.qFlow k t ≤ F.maxQ k) ∧
      (∀ i : Fin 1, ∀ t : Fin 1, D.voltage i.succ t = D.voltage i.castSucc t -
        (F.branchR i * D.pFlow i.succ t + F.branchX i * D.qFlow i.succ t) / F.vSubstation t) ∧
      (∃ k : Fin 2, ∃ t : Fin 1, D.voltage k t < 0.95 ∨ 1.05 < D.voltage k t) ∧
      ¬ IsDistFlowFeeder F D pRcEx := by
  let F : FeederParams 1 1 :=
    { branchR := fun _ ↦ (1 / 10 : ℝ)
      branchX := fun _ ↦ (1 / 20 : ℝ)
      qLoad := fun _ _ ↦ 0
      minP := fun _ ↦ -10
      maxP := fun _ ↦ 10
      minQ := fun _ ↦ -10
      maxQ := fun _ ↦ 10
      minV := fun _ ↦ 0.95
      maxV := fun _ ↦ 1.05
      vSubstation := fun _ ↦ 1 }
  let D : FeederVars 1 1 :=
    { pFlow := fun k _ ↦ (k.val : ℝ)
      qFlow := fun _ _ ↦ 0
      voltage := fun k _ ↦ 1 - (k.val : ℝ) / 10 }
  let pRcEx : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨F, D, pRcEx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [isPhysicalFeederParams_iff, F]
    norm_num
  · intro t
    simp [D, F]
  · intro k
    simp [F]
  · intro i t
    fin_cases i
    fin_cases t
    simp [D, pRcEx]
  · intro k t
    simp only [F, D]
    fin_cases k <;> norm_num
  · intro i t
    fin_cases i
    fin_cases t
    simp [D, F]
  · intro k t
    simp only [F, D]
    norm_num
  · intro i t
    fin_cases i
    fin_cases t
    simp [D, F]
  · refine ⟨1, 0, Or.inl ?_⟩
    simp [D]
    norm_num
  · intro hDist
    have hbd := hDist.voltage_bounds 1 0
    simp [F, D] at hbd
    linarith

/-! ## Modified IEEE 33-Bus Radial Topology and Base Quantities (`fig:IEEE33bus`, line 552) -/

/-- Parent bus map on 0-based `Fin 33` encoding the modified IEEE 33-bus radial feeder
(`fig:IEEE33bus`), where vertex `k` represents paper bus `k + 1`. Bus `0` is the root,
`1..17` form the main trunk, `18..21` branch off bus `1`, `22..24` branch off bus `2`, and
`25..32` branch off bus `5`. -/
def ieee33Parent (v : Fin 33) : Fin 33 :=
  if v = 0 then 0
  else if v.val ≤ 17 then ⟨v.val - 1, by omega⟩
  else if v = 18 then 1
  else if v.val ≤ 21 then ⟨v.val - 1, by omega⟩
  else if v = 22 then 2
  else if v.val ≤ 24 then ⟨v.val - 1, by omega⟩
  else if v = 25 then 5
  else ⟨v.val - 1, by omega⟩

theorem ieee33Parent_def (v : Fin 33) :
    ieee33Parent v =
      (if v = 0 then 0
      else if v.val ≤ 17 then ⟨v.val - 1, by omega⟩
      else if v = 18 then 1
      else if v.val ≤ 21 then ⟨v.val - 1, by omega⟩
      else if v = 22 then 2
      else if v.val ≤ 24 then ⟨v.val - 1, by omega⟩
      else if v = 25 then 5
      else ⟨v.val - 1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem ieee33Parent_apply (v : Fin 33) :
    ieee33Parent v =
      (if v = 0 then 0
      else if v.val ≤ 17 then ⟨v.val - 1, by omega⟩
      else if v = 18 then 1
      else if v.val ≤ 21 then ⟨v.val - 1, by omega⟩
      else if v = 22 then 2
      else if v.val ≤ 24 then ⟨v.val - 1, by omega⟩
      else if v = 25 then 5
      else ⟨v.val - 1, by omega⟩) :=
  rfl

/-- Every non-root bus in `ieee33Parent` has a strictly smaller parent index. -/
theorem ieee33Parent_lt {v : Fin 33} (hv : v ≠ 0) : (ieee33Parent v).val < v.val := by
  have hv0 : v.val ≠ 0 := Fin.val_ne_of_ne hv
  rw [ieee33Parent_apply]
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · contradiction
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos
  · subst h2; decide
  · dsimp only; omega
  · subst h4; decide
  · dsimp only; omega
  · subst h6; decide
  · dsimp only; omega

/-- Simple graph representing the radial IEEE 33-bus distribution feeder (`fig:IEEE33bus`). -/
def ieee33Graph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ (ieee33Parent u = v ∨ ieee33Parent v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem ieee33Graph_def :
    ieee33Graph =
      { Adj := fun u v ↦ u ≠ v ∧ (ieee33Parent u = v ∨ ieee33Parent v = u)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

@[simp, grind =]
theorem ieee33Graph_adj (u v : Fin 33) :
    ieee33Graph.Adj u v ↔ u ≠ v ∧ (ieee33Parent u = v ∨ ieee33Parent v = u) :=
  Iff.rfl

/-- Decidable adjacency instance for `ieee33Graph`. -/
instance instDecidableRelIeee33GraphAdj : DecidableRel ieee33Graph.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (ieee33Parent u = v ∨ ieee33Parent v = u))
    (ieee33Graph_adj u v).symm

/-- Every non-root bus is adjacent to its parent in `ieee33Graph`. -/
theorem ieee33Graph_adj_parent {v : Fin 33} (hv : v ≠ 0) :
    ieee33Graph.Adj v (ieee33Parent v) :=
  (ieee33Graph_adj v (ieee33Parent v)).2
    ⟨Fin.ne_of_gt (ieee33Parent_lt hv), Or.inl rfl⟩

/-- Six residential community bus locations in 0-based `Fin 33` corresponding to paper nodes
`{7, 14, 16, 17, 24, 30}` (`fig:IEEE33bus`, line 552). -/
def ieee33CommunityBuses : Fin 6 → Fin 33 :=
  ![6, 13, 15, 16, 23, 29]

theorem ieee33CommunityBuses_def :
    ieee33CommunityBuses = ![6, 13, 15, 16, 23, 29] :=
  rfl

@[simp, grind =]
theorem ieee33CommunityBuses_apply (i : Fin 6) :
    ieee33CommunityBuses i = ![6, 13, 15, 16, 23, 29] i :=
  rfl

/-- Base apparent power `S_{\mathrm{base}} = 10` MVA for the IEEE 33-bus network (line 552). -/
def ieee33SBaseMVA : ℝ := 10

theorem ieee33SBaseMVA_def : ieee33SBaseMVA = 10 := rfl

@[simp, grind =]
theorem ieee33SBaseMVA_eq : ieee33SBaseMVA = 10 := rfl

/-- Base line-to-line voltage `V_{\mathrm{base}} = 12.66` kV for the IEEE 33-bus network
(line 552). -/
def ieee33VBaseKV : ℝ := 12.66

theorem ieee33VBaseKV_def : ieee33VBaseKV = 12.66 := rfl

@[simp, grind =]
theorem ieee33VBaseKV_eq : ieee33VBaseKV = 12.66 := rfl

/-- Base impedance `Z_{\mathrm{base}} = V_{\mathrm{base}}^2 / S_{\mathrm{base}}` in Ohms
for the IEEE 33-bus network (line 552). -/
noncomputable def ieee33ZBaseOhm : ℝ := ieee33VBaseKV ^ 2 / ieee33SBaseMVA

theorem ieee33ZBaseOhm_def :
    ieee33ZBaseOhm = ieee33VBaseKV ^ 2 / ieee33SBaseMVA :=
  rfl

@[simp, grind =]
theorem ieee33ZBaseOhm_eq :
    ieee33ZBaseOhm = (12.66 : ℝ) ^ 2 / 10 := by
  rw [ieee33ZBaseOhm_def, ieee33VBaseKV_def, ieee33SBaseMVA_def]

/-- The IEEE 33-bus base impedance is strictly positive. -/
theorem ieee33ZBaseOhm_pos : 0 < ieee33ZBaseOhm := by
  rw [ieee33ZBaseOhm_eq]
  norm_num

/-- The six residential community buses are pairwise distinct. -/
theorem ieee33CommunityBuses_injective : Function.Injective ieee33CommunityBuses := by
  intro a b hab
  rw [ieee33CommunityBuses_apply, ieee33CommunityBuses_apply] at hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma ieee33Graph_reachable_zero_aux :
    ∀ n : ℕ, ∀ v : Fin 33, v.val ≤ n → ieee33Graph.Reachable 0 v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv)
    subst hv0
    exact SimpleGraph.Reachable.refl 0
  | succ n ih =>
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      exact SimpleGraph.Reachable.refl 0
    · have hp_lt : (ieee33Parent v).val < v.val := ieee33Parent_lt hv0
      have hp_reach : ieee33Graph.Reachable 0 (ieee33Parent v) :=
        ih (ieee33Parent v) (Nat.le_of_lt_succ (lt_of_lt_of_le hp_lt hv))
      exact hp_reach.trans (ieee33Graph_adj_parent hv0).symm.reachable

/-- Every bus in `ieee33Graph` is connected to every other bus via the root substation `0`. -/
theorem ieee33Graph_connected : ieee33Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hu : ieee33Graph.Reachable u 0 :=
    (ieee33Graph_reachable_zero_aux u.val u le_rfl).symm
  have hv : ieee33Graph.Reachable 0 v :=
    ieee33Graph_reachable_zero_aux v.val v le_rfl
  exact hu.trans hv

/-- Exact edge finset of `ieee33Graph` as the image of the 32 non-root parent-child pairs. -/
theorem ieee33Graph_edgeFinset_eq :
    ieee33Graph.edgeFinset =
      (Finset.univ.erase (0 : Fin 33)).image (fun v ↦ s(v, ieee33Parent v)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ieee33Graph_adj,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Sym2.eq_iff]
    constructor
    · rintro ⟨hne, hpar | hpar⟩
      · refine ⟨u, ?_, Or.inl ⟨rfl, hpar⟩⟩
        intro hu0
        apply hne
        rw [← hpar, hu0]
        simp
      · refine ⟨v, ?_, Or.inr ⟨rfl, hpar⟩⟩
        intro hv0
        apply hne
        rw [← hpar, hv0]
        simp
    · rintro ⟨w, hw0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨Fin.ne_of_gt (ieee33Parent_lt hw0), Or.inl rfl⟩
      · exact ⟨(Fin.ne_of_gt (ieee33Parent_lt hw0)).symm, Or.inr rfl⟩

/-- The IEEE 33-bus distribution network graph is a tree (`33` vertices and `32` edges). -/
theorem ieee33Graph_isTree : ieee33Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ieee33Graph_connected, ?_⟩
  have hinj :
      Set.InjOn (fun v : Fin 33 ↦ s(v, ieee33Parent v))
        (Finset.univ.erase (0 : Fin 33) : Set (Fin 33)) := by
    intro a ha b hb hab
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, _⟩ | ⟨ha_eq, hb_eq⟩
    · rfl
    · have hlt1 : (ieee33Parent b).val < b.val := ieee33Parent_lt hb
      have hlt2 : (ieee33Parent a).val < a.val := ieee33Parent_lt ha
      rw [← ha_eq] at hlt1
      rw [hb_eq] at hlt2
      omega
  have hcard : ieee33Graph.edgeFinset.card = 32 := by
    rw [ieee33Graph_edgeFinset_eq, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 33)), Finset.card_univ, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card, hcard]

private def ieee33Depth (v : Fin 33) : ℕ :=
  if v.val ≤ 17 then v.val
  else if v.val ≤ 21 then v.val - 16
  else v.val - 19

private lemma ieee33Depth_succ {v : Fin 33} (hv : v ≠ 0) :
    ieee33Depth v = ieee33Depth (ieee33Parent v) + 1 := by
  have hall : ∀ w : Fin 33, w ≠ 0 → ieee33Depth w = ieee33Depth (ieee33Parent w) + 1 := by
    decide
  exact hall v hv

private lemma exists_path_from_zero_aux :
    ∀ n : ℕ, ∀ v : Fin 33, v.val ≤ n →
      ∃ p : ieee33Graph.Walk 0 v,
        p.IsPath ∧ p.length = ieee33Depth v ∧ ∀ z ∈ p.support, z.val ≤ v.val := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext (Nat.eq_zero_of_le_zero hv)
    subst hv0
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
    · simp [ieee33Depth]
    · intro z hz
      simp at hz
      simp [hz]
  | succ n ih =>
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · simp [ieee33Depth]
      · intro z hz
        simp at hz
        simp [hz]
    · have hp_lt : (ieee33Parent v).val < v.val := ieee33Parent_lt hv0
      obtain ⟨p, hp_path, hp_len, hp_supp⟩ :=
        ih (ieee33Parent v) (Nat.le_of_lt_succ (lt_of_lt_of_le hp_lt hv))
      have hv_not_mem : v ∉ p.support := by
        intro hmem
        have hle := hp_supp v hmem
        omega
      have hadj : ieee33Graph.Adj (ieee33Parent v) v := (ieee33Graph_adj_parent hv0).symm
      refine ⟨p.concat hadj, hp_path.concat hv_not_mem hadj, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_concat, hp_len, ieee33Depth_succ hv0]
      · intro z hz
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact le_trans (hp_supp z hz) hp_lt.le
        · exact le_rfl

private lemma ieee33Graph_dist_zero (v : Fin 33) :
    ieee33Graph.dist 0 v = ieee33Depth v := by
  obtain ⟨p, hp_path, hp_len, _⟩ := exists_path_from_zero_aux v.val v le_rfl
  obtain ⟨q, hq_path, hq_len⟩ := ieee33Graph_isTree.connected.exists_path_of_dist 0 v
  have hsub : (⟨p, hp_path⟩ : ieee33Graph.Path 0 v) = ⟨q, hq_path⟩ :=
    (ieee33Graph_isTree.isAcyclic.subsingleton_path 0 v).elim _ _
  have heq : p = q := congrArg Subtype.val hsub
  rw [← hq_len, ← heq, hp_len]

/-- Substation graph distance to community bus 1 (node 7 in the paper, 0-based `6`). -/
theorem ieee33Graph_dist_zero_6 : ieee33Graph.dist 0 6 = 6 := by
  rw [ieee33Graph_dist_zero]
  simp [ieee33Depth]

/-- Substation graph distance to community bus 2 (node 14 in the paper, 0-based `13`). -/
theorem ieee33Graph_dist_zero_13 : ieee33Graph.dist 0 13 = 13 := by
  rw [ieee33Graph_dist_zero]
  simp [ieee33Depth]

/-- Substation graph distance to community bus 3 (node 16 in the paper, 0-based `15`). -/
theorem ieee33Graph_dist_zero_15 : ieee33Graph.dist 0 15 = 15 := by
  rw [ieee33Graph_dist_zero]
  simp [ieee33Depth]

/-- Substation graph distance to community bus 4 (node 17 in the paper, 0-based `16`). -/
theorem ieee33Graph_dist_zero_16 : ieee33Graph.dist 0 16 = 16 := by
  rw [ieee33Graph_dist_zero]
  simp [ieee33Depth]

/-- Substation graph distance to community bus 5 (node 24 in the paper, 0-based `23`). -/
theorem ieee33Graph_dist_zero_23 : ieee33Graph.dist 0 23 = 4 := by
  rw [ieee33Graph_dist_zero]
  simp [ieee33Depth]

/-- Substation graph distance to community bus 6 (node 30 in the paper, 0-based `29`). -/
theorem ieee33Graph_dist_zero_29 : ieee33Graph.dist 0 29 = 10 := by
  rw [ieee33Graph_dist_zero]
  simp [ieee33Depth]

/-- Concrete non-degenerate feasible linearized DistFlow solution on `I = 33, H = 24` with
substation voltage `1.0` pu, strictly positive branch resistances and reactances, nonzero active
and reactive flows, and `[0.95, 1.05]` pu voltage limits satisfied at every bus and hour. -/
theorem exists_feasible_distFlow_33 :
    ∃ (F : FeederParams 33 24) (D : FeederVars 33 24) (pRcEx : Fin 33 → Fin 24 → ℝ),
      IsPhysicalFeederParams F ∧
      IsDistFlowFeeder F D pRcEx ∧
      IsSubstationAnchored F D ∧
      (∀ t : Fin 24, F.vSubstation t = 1) ∧
      (∀ i : Fin 33, 0 < F.branchR i ∧ 0 < F.branchX i) ∧
      (∀ k : Fin 34, F.minV k = 0.95 ∧ F.maxV k = 1.05) ∧
      (∀ k : Fin 34, ∀ t : Fin 24, D.pFlow k t ≠ 0 ∧ D.qFlow k t ≠ 0) := by
  let F : FeederParams 33 24 :=
    { branchR := fun _ ↦ (1 / 1000 : ℝ)
      branchX := fun _ ↦ (1 / 1000 : ℝ)
      qLoad := fun _ _ ↦ (1 / 1000 : ℝ)
      minP := fun _ ↦ 0
      maxP := fun _ ↦ 1
      minQ := fun _ ↦ 0
      maxQ := fun _ ↦ 1
      minV := fun _ ↦ 0.95
      maxV := fun _ ↦ 1.05
      vSubstation := fun _ ↦ 1 }
  let D : FeederVars 33 24 :=
    { pFlow := fun k _ ↦ (1 / 10 : ℝ) + (k.val : ℝ) / 1000
      qFlow := fun k _ ↦ (1 / 10 : ℝ) - (k.val : ℝ) / 1000
      voltage := fun k _ ↦ 1 - (k.val : ℝ) / 5000 }
  let pRcEx : Fin 33 → Fin 24 → ℝ := fun _ _ ↦ (1 / 1000 : ℝ)
  refine ⟨F, D, pRcEx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [isPhysicalFeederParams_iff, F]
    norm_num
  · rw [isDistFlowFeeder_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t
      simp only [D, pRcEx, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    · intro k t
      have hk : (k.val : ℝ) ≤ 33 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
      simp only [F, D]
      constructor <;> linarith
    · intro i t
      simp only [D, F, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    · intro k t
      have hk : (k.val : ℝ) ≤ 33 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
      simp only [F, D]
      constructor <;> linarith
    · intro i t
      simp only [D, F, Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    · intro k t
      have hk : (k.val : ℝ) ≤ 33 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
      simp only [F, D]
      constructor <;> linarith
  · intro t
    simp [D, F]
  · intro t
    simp [F]
  · intro i
    simp [F]
  · intro k
    simp [F]
  · intro k t
    have hk : (k.val : ℝ) ≤ 33 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
    simp only [D]
    constructor <;> linarith

end Papers.arxiv_2502_09290
