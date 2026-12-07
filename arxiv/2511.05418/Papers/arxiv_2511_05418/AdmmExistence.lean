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

public import Papers.arxiv_2511_05418.BoundsAndADMM

import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ADMM Subproblem Minimizer and Recursive Trajectory Existence

Formalizes subproblem argmin existence for ADMM Step I and recursive trajectory construction for
the consensus ADMM algorithm in Section 2.4 of Santosuosso et al. (`arXiv:2511.05418`):

1. **VPP power balancing subproblem (`CascadeVPP.exists_isMinOn_admmBalancingSubObj`)**:
   clamping energy bids `e_{ω,t}` to a scenario-uniform physical envelope preserves bidding-curve
   monotonicity, restores power balance with bounded imbalance variables, and does not increase the
   augmented Lagrangian subproblem objective under `0 ≤ P_ω` and
   `\hat{π}^{E↓}_{ω,t} ≤ \hat{π}^E_{ω,t} ≤ \hat{π}^{E↑}_{ω,t}`, reducing argmin existence to
   Weierstrass's theorem (`IsCompact.exists_isMinOn`) on a compact box.
2. **Local hydropower subproblem (`CascadeVPP.exists_isMinOn_admmHydroSubObj_closure`,
   `CascadeVPP.exists_isMinOn_admmHydroSubObj`)**:
   introduces the closed-segment operational-curve relaxation
   (`CascadeVPP.SatisfiesOperationalCurveClosed`, `CascadeVPP.IsHydroSubClosureFeasible`), proves
   quadratic coercivity (`ρ > 0`) on upstream inflow copies together with box bounds on all local
   variables to establish argmin existence on the closure, and upgrades to the strict-inequality
   feasible set `\Gamma_{n,\omega}` under the structural operational-curve recourse condition
   `CascadeVPP.HasStrictOperationalRecourse` (instantiated in particular when every closed-segment
   schedule satisfies `CascadeVPP.SatisfiesStrictOperationalCurveUpper`).
3. **ADMM Step I & recursive trajectory (`CascadeVPP.exists_isAdmmStepI`,
   `CascadeVPP.exists_isAdmmTrajectory`, `CascadeVPP.bddBelow_dualHydroSubObj_of_zero_up`,
   `CascadeVPP.exists_isAdmmTrajectory_with_valid_dualLowerBound`,
   `CascadeVPP.exists_isAdmmTrajectory_with_valid_dualLowerBound_single_plant`)**:
   combines the subproblem minimizers to construct full ADMM trajectories `(z^B_k, z^H_k, z^G_k,
   \boldsymbol{\lambda}_k)` recursively from any feasible centralized schedule, establishes
   pointwise dual balance at every iteration when initialized at `\boldsymbol{\lambda}_0 = 0`, and
   derives the valid extended-real dual lower bound `D(\boldsymbol{\lambda}_k) ≤ (J^\star : EReal)`
   unconditionally for all `N` and all `k` (and finite real-valued bounds for `N = 1`).
-/

public section

namespace Papers.arxiv_2511_05418

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

section TopologyHelpers

private lemma isClosed_forall {α ι : Type*} [TopologicalSpace α] {p : ι → α → Prop}
    (hp : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  have heq : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; simp
  rw [heq]
  exact isClosed_iInter hp

private lemma isClosed_and {α : Type*} [TopologicalSpace α] {p q : α → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) : IsClosed {x | p x ∧ q x} :=
  hp.inter hq

private lemma isClosed_le_of_cont {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {x | f x ≤ g x} :=
  isClosed_le hf hg

private lemma isClosed_eq_of_cont {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {x | f x = g x} :=
  isClosed_eq hf hg

private lemma isClosed_isBinary {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : IsClosed {x | Optimization.IsBinary (f x)} := by
  have heq : {x | Optimization.IsBinary (f x)} = {x | f x = 0} ∪ {x | f x = 1} := by
    ext x
    simp [Optimization.isBinary_iff]
  rw [heq]
  exact (isClosed_eq_of_cont hf continuous_const).union (isClosed_eq_of_cont hf continuous_const)

end TopologyHelpers

section BalancingSubproblemExistence

/-- Stagewise absolute VPP generation envelope `B^{bal}_{ω,t}` (MWh) at `(ω, t)`. -/
def balStageBound (ω : Fin Ω) (t : Fin T) : ℝ :=
  ((∑ n : Fin N, |M.pHMax n ω t|) + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|

lemma balStageBound_def (ω : Fin Ω) (t : Fin T) :
    M.balStageBound ω t =
      ((∑ n : Fin N, |M.pHMax n ω t|) + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt| := by rfl

/-- Scenario-uniform absolute VPP generation envelope `B^{bal}_t = \sum_ω B^{bal}_{ω,t}` (MWh)
at time step `t`. -/
def balBound (t : Fin T) : ℝ :=
  ∑ ω : Fin Ω, M.balStageBound ω t

lemma balBound_def (t : Fin T) :
    M.balBound t = ∑ ω : Fin Ω, M.balStageBound ω t := by rfl

private lemma balStageBound_nonneg (ω : Fin Ω) (t : Fin T) : 0 ≤ M.balStageBound ω t := by
  rw [balStageBound_def]
  have h1 : 0 ≤ ∑ n : Fin N, |M.pHMax n ω t| := Finset.sum_nonneg fun n _ ↦ abs_nonneg _
  have h2 : 0 ≤ |M.pWind ω t| := abs_nonneg _
  have h3 : 0 ≤ |M.pSolar ω t| := abs_nonneg _
  have h4 : 0 ≤ |M.dt| := abs_nonneg _
  positivity

private lemma balBound_nonneg (t : Fin T) : 0 ≤ M.balBound t :=
  Finset.sum_nonneg fun ω _ ↦ M.balStageBound_nonneg ω t

private lemma balStageBound_le_balBound (ω : Fin Ω) (t : Fin T) :
    M.balStageBound ω t ≤ M.balBound t :=
  Finset.single_le_sum (fun ω' _ ↦ M.balStageBound_nonneg ω' t) (Finset.mem_univ ω)

private def balSupply (zB : BalancingVar N T Ω) (ω : Fin Ω) (t : Fin T) : ℝ :=
  (∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t) * M.dt

private lemma abs_balSupply_le_balBound {zB : BalancingVar N T Ω}
    (hP : ∀ n ω t, M.SatisfiesPowerLimits (zB.pHBar n ω t) n ω t)
    (ω : Fin Ω) (t : Fin T) :
    |M.balSupply zB ω t| ≤ M.balBound t := by
  simp only [satisfiesPowerLimits_def] at hP
  have hSum : |∑ n : Fin N, zB.pHBar n ω t| ≤ ∑ n : Fin N, |M.pHMax n ω t| := by
    calc
      |∑ n : Fin N, zB.pHBar n ω t| = ∑ n : Fin N, zB.pHBar n ω t :=
        abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ (hP n ω t).1)
      _ ≤ ∑ n : Fin N, M.pHMax n ω t := Finset.sum_le_sum fun n _ ↦ (hP n ω t).2
      _ ≤ ∑ n : Fin N, |M.pHMax n ω t| := Finset.sum_le_sum fun n _ ↦ le_abs_self _
  have hTot :
      |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t| ≤
        (∑ n : Fin N, |M.pHMax n ω t|) + |M.pWind ω t| + |M.pSolar ω t| := by
    calc
      |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t|
          ≤ |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t| + |M.pSolar ω t| := abs_add_le _ _
      _ ≤ |∑ n : Fin N, zB.pHBar n ω t| + |M.pWind ω t| + |M.pSolar ω t| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (∑ n : Fin N, |M.pHMax n ω t|) + |M.pWind ω t| + |M.pSolar ω t| := by linarith
  calc
    |M.balSupply zB ω t|
        = |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t| * |M.dt| := abs_mul _ _
    _ ≤ M.balStageBound ω t :=
        mul_le_mul_of_nonneg_right hTot (abs_nonneg M.dt)
    _ ≤ M.balBound t := M.balStageBound_le_balBound ω t

private def clampBalOffer (zB : BalancingVar N T Ω) (ω : Fin Ω) (t : Fin T) : ℝ :=
  max (-M.balBound t) (min (M.balBound t) (zB.e ω t))

private lemma clampBalOffer_mem_Icc (zB : BalancingVar N T Ω) (ω : Fin Ω) (t : Fin T) :
    M.clampBalOffer zB ω t ∈ Set.Icc (-M.balBound t) (M.balBound t) := by
  have hB : 0 ≤ M.balBound t := M.balBound_nonneg t
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private def clampBalancingVar (zB : BalancingVar N T Ω) : BalancingVar N T Ω where
  e := fun ω t ↦ M.clampBalOffer zB ω t
  deltaUp := fun ω t ↦ max (M.clampBalOffer zB ω t - M.balSupply zB ω t) 0
  deltaDown := fun ω t ↦ max (M.balSupply zB ω t - M.clampBalOffer zB ω t) 0
  pHBar := zB.pHBar

private lemma clampBalancingVar_feasible {zB : BalancingVar N T Ω}
    (hzB : M.IsBalancingFeasible zB) :
    M.IsBalancingFeasible (M.clampBalancingVar zB) := by
  rw [isBalancingFeasible_def] at hzB ⊢
  rcases hzB with ⟨hP, hBal, hMon⟩
  simp only [satisfiesBiddingCurveMonotonicity_def] at hMon
  refine ⟨hP, fun ω t ↦ ?_, fun t ↦ ?_⟩
  · rw [satisfiesPowerBalance_def]
    refine ⟨?_, le_max_right _ _, le_max_right _ _⟩
    dsimp only [clampBalancingVar]
    rcases le_total (M.clampBalOffer zB ω t) (M.balSupply zB ω t) with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      dsimp only [balSupply]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
      dsimp only [balSupply]
      ring
  · rw [satisfiesBiddingCurveMonotonicity_def]
    intro ω ω' hne
    have hClampMono : ∀ x y : ℝ, x ≤ y →
        max (-M.balBound t) (min (M.balBound t) x) ≤
          max (-M.balBound t) (min (M.balBound t) y) :=
      fun x y hxy ↦ max_le_max_left _ (min_le_min_left _ hxy)
    have hOrig := hMon t ω ω' hne
    dsimp only [clampBalancingVar, clampBalOffer]
    rcases lt_trichotomy (M.piE ω t) (M.piE ω' t) with hlt | heq | hgt
    · have hPiNeg : M.piE ω t - M.piE ω' t < 0 := sub_neg.mpr hlt
      have heLe : zB.e ω t ≤ zB.e ω' t := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos hPiNeg.le (sub_nonpos.mpr (hClampMono _ _ heLe))
    · simp [heq]
    · have hPiPos : 0 < M.piE ω t - M.piE ω' t := sub_pos.mpr hgt
      have heLe : zB.e ω' t ≤ zB.e ω t := by nlinarith
      exact mul_nonneg hPiPos.le (sub_nonneg.mpr (hClampMono _ _ heLe))

private lemma clampBalancingVar_obj_le
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t)
    {zB : BalancingVar N T Ω} (hzB : M.IsBalancingFeasible zB)
    (lam : DualMultiplier N T Ω) (ρ : ℝ) (zG : GlobalCouplingVar N T Ω) :
    M.admmBalancingSubObj lam ρ zG (M.clampBalancingVar zB) ≤
      M.admmBalancingSubObj lam ρ zG zB := by
  rw [isBalancingFeasible_def] at hzB
  rw [admmBalancingSubObj_def, admmBalancingSubObj_def]
  refine add_le_add ?_ le_rfl
  rw [objective_def, objective_def]
  refine Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hProb ω)
  have hSup := abs_le.mp (M.abs_balSupply_le_balBound hzB.1 ω t)
  have hBal := hzB.2.1 ω t
  rw [satisfiesPowerBalance_def] at hBal
  rcases hBal with ⟨hEq, hUp0, hDn0⟩
  set s := M.balSupply zB ω t
  have hsEq : s = (∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t) * M.dt := rfl
  rw [← hsEq] at hEq
  set e' := M.clampBalOffer zB ω t
  set u' := max (e' - s) 0
  set d' := max (s - e') 0
  have hu'Le : u' ≤ zB.deltaUp ω t := by
    refine max_le ?_ hUp0
    have he'Le : e' ≤ max (-M.balBound t) (zB.e ω t) :=
      max_le_max_left _ (min_le_right _ _)
    have h1 : -M.balBound t - s ≤ zB.deltaUp ω t := by linarith [hSup.1]
    have h2 : zB.e ω t - s ≤ zB.deltaUp ω t := by linarith
    rcases le_total (-M.balBound t) (zB.e ω t) with h | h
    · rw [max_eq_right h] at he'Le; linarith
    · rw [max_eq_left h] at he'Le; linarith
  have hd'Le : d' ≤ zB.deltaDown ω t := by
    refine max_le ?_ hDn0
    have he'Ge : min (M.balBound t) (zB.e ω t) ≤ e' := le_max_right _ _
    have h1 : s - M.balBound t ≤ zB.deltaDown ω t := by linarith [hSup.2]
    have h2 : s - zB.e ω t ≤ zB.deltaDown ω t := by linarith
    rcases le_total (M.balBound t) (zB.e ω t) with h | h
    · rw [min_eq_left h] at he'Ge; linarith
    · rw [min_eq_right h] at he'Ge; linarith
  have he'Eq : e' = s + u' - d' := by
    dsimp only [u', d']
    rcases le_total e' s with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
  have heEq : zB.e ω t = s + zB.deltaUp ω t - zB.deltaDown ω t := by linarith
  have hAlpha : 0 ≤ M.piEUp ω t - M.piE ω t := sub_nonneg.mpr (hPrices ω t).2
  have hBeta : 0 ≤ M.piE ω t - M.piEDown ω t := sub_nonneg.mpr (hPrices ω t).1
  have h1 : (M.piEUp ω t - M.piE ω t) * u' ≤ (M.piEUp ω t - M.piE ω t) * zB.deltaUp ω t :=
    mul_le_mul_of_nonneg_left hu'Le hAlpha
  have h2 : (M.piE ω t - M.piEDown ω t) * d' ≤ (M.piE ω t - M.piEDown ω t) * zB.deltaDown ω t :=
    mul_le_mul_of_nonneg_left hd'Le hBeta
  dsimp only [clampBalancingVar]
  change M.piEUp ω t * u' - M.piEDown ω t * d' - M.piE ω t * e' ≤
    M.piEUp ω t * zB.deltaUp ω t - M.piEDown ω t * zB.deltaDown ω t - M.piE ω t * zB.e ω t
  rw [he'Eq, heEq]
  linarith

private abbrev BalancingCoord (N T Ω : ℕ) :=
  (Fin N → Fin Ω → Fin T → ℝ) × (Fin 3 → Fin Ω → Fin T → ℝ)

private def toBalancingCoord {N T Ω : ℕ} (zB : BalancingVar N T Ω) : BalancingCoord N T Ω :=
  (zB.pHBar, fun k ↦ match k with
    | 0 => zB.e
    | 1 => zB.deltaUp
    | 2 => zB.deltaDown)

private def ofBalancingCoord {N T Ω : ℕ} (c : BalancingCoord N T Ω) : BalancingVar N T Ω where
  e := c.2 0
  deltaUp := c.2 1
  deltaDown := c.2 2
  pHBar := c.1

private def balCompactBox : Set (BalancingCoord N T Ω) :=
  (Set.univ.pi fun n ↦ Set.univ.pi fun ω ↦ Set.univ.pi fun t ↦ Set.Icc 0 (M.pHMax n ω t)) ×ˢ
  (Set.univ.pi fun k : Fin 3 ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun t ↦
    if k.val = 0 then Set.Icc (-M.balBound t) (M.balBound t) else Set.Icc 0 (2 * M.balBound t))

private lemma isCompact_balCompactBox : IsCompact M.balCompactBox := by
  refine IsCompact.prod ?_ ?_
  · exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc
  · refine isCompact_univ_pi fun k ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun t ↦ ?_
    split_ifs <;> exact isCompact_Icc

private lemma clampBalancingVar_mem_balCompactBox {zB : BalancingVar N T Ω}
    (hzB : M.IsBalancingFeasible zB) :
    toBalancingCoord (M.clampBalancingVar zB) ∈ M.balCompactBox := by
  rw [isBalancingFeasible_def] at hzB
  have hP := hzB.1
  simp only [satisfiesPowerLimits_def] at hP
  refine ⟨fun n _ ω _ t _ ↦ ⟨(hP n ω t).1, (hP n ω t).2⟩, ?_⟩
  intro k _ ω _ t _
  have hB : 0 ≤ M.balBound t := M.balBound_nonneg t
  have he := M.clampBalOffer_mem_Icc zB ω t
  have hs := abs_le.mp (M.abs_balSupply_le_balBound hzB.1 ω t)
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, toBalancingCoord, clampBalancingVar]
    exact he
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, toBalancingCoord,
      clampBalancingVar]
    exact ⟨le_max_right _ _, max_le (by linarith [he.2, hs.1]) (by linarith)⟩
  · simp only [Fin.reduceFinMk, OfNat.ofNat_ne_zero, ↓reduceIte, toBalancingCoord,
      clampBalancingVar]
    exact ⟨le_max_right _ _, max_le (by linarith [he.1, hs.2]) (by linarith)⟩

private lemma isClosed_balancingFeasibleCoord :
    IsClosed {c : BalancingCoord N T Ω |
      M.IsBalancingFeasible (ofBalancingCoord (N := N) (T := T) (Ω := Ω) c)} := by
  have h1 : IsClosed {c : BalancingCoord N T Ω |
      ∀ n ω t, M.SatisfiesPowerLimits
        ((ofBalancingCoord (N := N) (T := T) (Ω := Ω) c).pHBar n ω t) n ω t} := by
    refine isClosed_forall fun n ↦ isClosed_forall fun ω ↦ isClosed_forall fun t ↦ ?_
    dsimp only [ofBalancingCoord]
    simp_rw [satisfiesPowerLimits_def]
    exact (isClosed_le_of_cont continuous_const (by fun_prop)).inter
      (isClosed_le_of_cont (by fun_prop) continuous_const)
  have h2 : IsClosed {c : BalancingCoord N T Ω |
      ∀ ω t, M.SatisfiesPowerBalance
        (fun n ↦ (ofBalancingCoord (N := N) (T := T) (Ω := Ω) c).pHBar n ω t)
        ((ofBalancingCoord (N := N) (T := T) (Ω := Ω) c).e ω t)
        ((ofBalancingCoord (N := N) (T := T) (Ω := Ω) c).deltaUp ω t)
        ((ofBalancingCoord (N := N) (T := T) (Ω := Ω) c).deltaDown ω t) ω t} := by
    refine isClosed_forall fun ω ↦ isClosed_forall fun t ↦ ?_
    dsimp only [ofBalancingCoord]
    simp_rw [satisfiesPowerBalance_def]
    have hBalEq : Continuous fun c : BalancingCoord N T Ω ↦
        (∑ n : Fin N, c.1 n ω t + M.pWind ω t + M.pSolar ω t) * M.dt -
          c.2 0 ω t - c.2 2 ω t + c.2 1 ω t := by fun_prop
    refine isClosed_and (isClosed_eq_of_cont hBalEq continuous_const) ?_
    exact isClosed_and (isClosed_le_of_cont continuous_const (by fun_prop))
      (isClosed_le_of_cont continuous_const (by fun_prop))
  have h3 : IsClosed {c : BalancingCoord N T Ω |
      ∀ t, M.SatisfiesBiddingCurveMonotonicity
        (fun ω ↦ (ofBalancingCoord (N := N) (T := T) (Ω := Ω) c).e ω t) t} := by
    classical
    simp_rw [satisfiesBiddingCurveMonotonicity_def]
    refine isClosed_forall fun t ↦ isClosed_forall fun ω ↦ isClosed_forall fun ω' ↦ ?_
    dsimp only [ofBalancingCoord]
    by_cases hne : ω' ≠ ω
    · have heq : {c : BalancingCoord N T Ω |
          ω' ≠ ω → (M.piE ω t - M.piE ω' t) * (c.2 0 ω t - c.2 0 ω' t) ≥ 0} =
          {c : BalancingCoord N T Ω |
            (0 : ℝ) ≤ (M.piE ω t - M.piE ω' t) * (c.2 0 ω t - c.2 0 ω' t)} := by
        ext c; simp [hne, ge_iff_le]
      rw [heq]
      exact isClosed_le_of_cont continuous_const (by fun_prop)
    · have heq : {c : BalancingCoord N T Ω |
          ω' ≠ ω → (M.piE ω t - M.piE ω' t) * (c.2 0 ω t - c.2 0 ω' t) ≥ 0} = Set.univ := by
        ext c; simp [hne]
      rw [heq]
      exact isClosed_univ
  simp_rw [isBalancingFeasible_def]
  exact h1.inter (h2.inter h3)

private lemma continuous_admmBalancingSubObj_coord
    (lam : DualMultiplier N T Ω) (ρ : ℝ) (zG : GlobalCouplingVar N T Ω) :
    Continuous fun c : BalancingCoord N T Ω ↦
      M.admmBalancingSubObj lam ρ zG (ofBalancingCoord (N := N) (T := T) (Ω := Ω) c) := by
  have heq : (fun c : BalancingCoord N T Ω ↦
      M.admmBalancingSubObj lam ρ zG (ofBalancingCoord (N := N) (T := T) (Ω := Ω) c)) =
      fun c ↦
        (∑ ω : Fin Ω, ∑ t : Fin T,
          M.prob ω * (M.piEUp ω t * c.2 1 ω t - M.piEDown ω t * c.2 2 ω t -
            M.piE ω t * c.2 0 ω t)) +
        ∑ n : Fin N, ∑ ω : Fin Ω,
          ((∑ t : Fin T, lam.barP n ω t * c.1 n ω t) +
            (ρ / 2) * ∑ t : Fin T, (c.1 n ω t - zG.pH n ω t) ^ 2) := by
    funext c
    rw [admmBalancingSubObj_def, objective_def]
    rfl
  rw [heq]
  fun_prop

/-- Existence of a global minimizer for the VPP power balancing ADMM subproblem over `\Xi`. -/
theorem exists_isMinOn_admmBalancingSubObj
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t)
    (hNonempty : ∃ zB : BalancingVar N T Ω, M.IsBalancingFeasible zB)
    (lam : DualMultiplier N T Ω) (ρ : ℝ) (zG : GlobalCouplingVar N T Ω) :
    ∃ zB : BalancingVar N T Ω,
      M.IsBalancingFeasible zB ∧
      IsMinOn (M.admmBalancingSubObj lam ρ zG) {zB' | M.IsBalancingFeasible zB'} zB := by
  let S : Set (BalancingCoord N T Ω) :=
    M.balCompactBox ∩
      {c | M.IsBalancingFeasible (ofBalancingCoord (N := N) (T := T) (Ω := Ω) c)}
  have hSCompact : IsCompact S :=
    M.isCompact_balCompactBox.inter_right M.isClosed_balancingFeasibleCoord
  obtain ⟨zB₀, hzB₀⟩ := hNonempty
  have hSNonempty : S.Nonempty :=
    ⟨toBalancingCoord (M.clampBalancingVar zB₀),
      M.clampBalancingVar_mem_balCompactBox hzB₀,
      M.clampBalancingVar_feasible hzB₀⟩
  obtain ⟨cStar, hcStarMem, hcStarMin⟩ :=
    hSCompact.exists_isMinOn hSNonempty
      (M.continuous_admmBalancingSubObj_coord lam ρ zG).continuousOn
  refine ⟨ofBalancingCoord cStar, hcStarMem.2, ?_⟩
  intro zB' hzB'
  let cClamp := toBalancingCoord (M.clampBalancingVar zB')
  have hcClampMem : cClamp ∈ S :=
    ⟨M.clampBalancingVar_mem_balCompactBox hzB', M.clampBalancingVar_feasible hzB'⟩
  have h1 : M.admmBalancingSubObj lam ρ zG (ofBalancingCoord cStar) ≤
      M.admmBalancingSubObj lam ρ zG (ofBalancingCoord cClamp) :=
    hcStarMin hcClampMem
  have h2 : M.admmBalancingSubObj lam ρ zG (ofBalancingCoord cClamp) ≤
      M.admmBalancingSubObj lam ρ zG zB' :=
    M.clampBalancingVar_obj_le hProb hPrices hzB' lam ρ zG
  exact h1.trans h2

end BalancingSubproblemExistence

section HydroSubproblemExistence

/-- Closed-segment relaxation of the piecewise-linear operational curve constraints
(Eq. `(4b)`, `bare_jrnl_new_sample4.tex:264–266`, with `≤` on the upper Big-`M` bound). -/
def SatisfiesOperationalCurveClosed (n : Fin N) (qIn zFbl : ℝ) (bOc : Fin (sOc n) → ℝ) : Prop :=
  (∀ i : Fin (sOc n), bOc i * M.qInSeg n i.castSucc ≤ qIn) ∧
  (∀ i : Fin (sOc n),
    qIn ≤ bOc i * M.qInSeg n i.succ + (1 - bOc i) * M.mOc) ∧
  (∑ i : Fin (sOc n), bOc i = 1) ∧
  ((∑ i : Fin (sOc n), M.zFblSegMin n i * bOc i) ≤ zFbl ∧
    zFbl ≤ ∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i)

lemma satisfiesOperationalCurveClosed_def (n : Fin N) (qIn zFbl : ℝ) (bOc : Fin (sOc n) → ℝ) :
    M.SatisfiesOperationalCurveClosed n qIn zFbl bOc ↔
      (∀ i : Fin (sOc n), bOc i * M.qInSeg n i.castSucc ≤ qIn) ∧
      (∀ i : Fin (sOc n),
        qIn ≤ bOc i * M.qInSeg n i.succ + (1 - bOc i) * M.mOc) ∧
      (∑ i : Fin (sOc n), bOc i = 1) ∧
      ((∑ i : Fin (sOc n), M.zFblSegMin n i * bOc i) ≤ zFbl ∧
        zFbl ≤ ∑ i : Fin (sOc n), M.zFblSegMax n i * bOc i) := Iff.rfl

/-- Closed-segment relaxation `\overline{\Gamma}_{n,\omega}` of the local hydropower
scheduling subproblem feasible set `\Gamma_{n,\omega}`. -/
noncomputable def IsHydroSubClosureFeasible [NeZero T] (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) : Prop :=
  (∀ t : Fin T, zH.h t = zH.zFbl t - M.zTlr n) ∧
  M.SatisfiesForebayDynamics
      (fun t ↦ M.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) n ω t)
      (fun t ↦ zH.qBrBar t + zH.qTrBar t) zH.zFbl n ω ∧
  M.SatisfiesRampLimit zH.qTrBar n ω ∧
  ∀ t : Fin T,
    let qInVal := M.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) n ω t
    let hVal := zH.zFbl t - M.zTlr n
    M.SatisfiesOperationalCurveClosed n qInVal (zH.zFbl t) (zH.bOc t) ∧
    M.SatisfiesBarrageSafety n (zH.qBrBar t) (zH.zFbl t) (zH.bBr t) (zH.bOc t) ∧
    M.SatisfiesTurbineBounds (zH.qTrBar t) n ∧
    M.SatisfiesMcCormickHydro (zH.pHTilde t) (zH.qTrBar t) hVal n ∧
    M.SatisfiesPowerLimits (zH.pHTilde t) n ω t ∧
    Optimization.IsBinary (zH.bBr t) ∧
    (∀ i : Fin (sOc n), Optimization.IsBinary (zH.bOc t i))

lemma isHydroSubClosureFeasible_def [NeZero T] (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) :
    M.IsHydroSubClosureFeasible n ω zH ↔
      (∀ t : Fin T, zH.h t = zH.zFbl t - M.zTlr n) ∧
      M.SatisfiesForebayDynamics
          (fun t ↦ M.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) n ω t)
          (fun t ↦ zH.qBrBar t + zH.qTrBar t) zH.zFbl n ω ∧
      M.SatisfiesRampLimit zH.qTrBar n ω ∧
      ∀ t : Fin T,
        let qInVal := M.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) n ω t
        let hVal := zH.zFbl t - M.zTlr n
        M.SatisfiesOperationalCurveClosed n qInVal (zH.zFbl t) (zH.bOc t) ∧
        M.SatisfiesBarrageSafety n (zH.qBrBar t) (zH.zFbl t) (zH.bBr t) (zH.bOc t) ∧
        M.SatisfiesTurbineBounds (zH.qTrBar t) n ∧
        M.SatisfiesMcCormickHydro (zH.pHTilde t) (zH.qTrBar t) hVal n ∧
        M.SatisfiesPowerLimits (zH.pHTilde t) n ω t ∧
        Optimization.IsBinary (zH.bBr t) ∧
        (∀ i : Fin (sOc n), Optimization.IsBinary (zH.bOc t i)) := Iff.rfl

/-- Strict upper Big-`M` operational-curve condition distinguishing `\Gamma_{n,\omega}` inside
its closed-segment relaxation `\overline{\Gamma}_{n,\omega}`. -/
def SatisfiesStrictOperationalCurveUpper (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) : Prop :=
  ∀ (t : Fin T) (i : Fin (sOc n)),
    M.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) n ω t <
      zH.bOc t i * M.qInSeg n i.succ + (1 - zH.bOc t i) * M.mOc

lemma satisfiesStrictOperationalCurveUpper_def (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) :
    M.SatisfiesStrictOperationalCurveUpper n ω zH ↔
      ∀ (t : Fin T) (i : Fin (sOc n)),
        M.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) n ω t <
          zH.bOc t i * M.qInSeg n i.succ + (1 - zH.bOc t i) * M.mOc := by rfl

/-- Every local hydropower schedule feasible in `\Gamma_{n,\omega}` belongs to the
closed-segment relaxation `\overline{\Gamma}_{n,\omega}`. -/
theorem IsHydroSubFeasible.toClosure [NeZero T] {M : CascadeVPP N T Ω sOc}
    {n : Fin N} {ω : Fin Ω} {zH : HydroSubVar T (sOc n)}
    (hzH : M.IsHydroSubFeasible n ω zH) :
    M.IsHydroSubClosureFeasible n ω zH := by
  rw [isHydroSubFeasible_def, satisfiesLocalHydroPlant_def] at hzH
  rcases hzH with ⟨hHead, hDyn, hRamp, hStep⟩
  refine ⟨hHead, hDyn, hRamp, fun t ↦ ?_⟩
  rcases hStep t with ⟨hOc, hBr, hTr, hMc, hP, hbBr, hbOc⟩
  rw [satisfiesOperationalCurve_def] at hOc
  rcases hOc with ⟨hLo, hHi, hSum, hZ⟩
  exact ⟨⟨hLo, fun i ↦ (hHi i).le, hSum, hZ⟩, hBr, hTr, hMc, hP, hbBr, hbOc⟩

/-- Every local hydropower schedule feasible in `\Gamma_{n,\omega}` satisfies the strict upper
Big-`M` operational-curve inequality. -/
theorem IsHydroSubFeasible.satisfiesStrictOperationalCurveUpper [NeZero T]
    {M : CascadeVPP N T Ω sOc} {n : Fin N} {ω : Fin Ω} {zH : HydroSubVar T (sOc n)}
    (hzH : M.IsHydroSubFeasible n ω zH) :
    M.SatisfiesStrictOperationalCurveUpper n ω zH := by
  rw [isHydroSubFeasible_def, satisfiesLocalHydroPlant_def] at hzH
  intro t
  have hOc := (hzH.2.2.2 t).1
  rw [satisfiesOperationalCurve_def] at hOc
  exact hOc.2.1

/-- Any schedule in the closed-segment relaxation `\overline{\Gamma}_{n,\omega}` that satisfies
the strict upper Big-`M` operational-curve condition belongs to `\Gamma_{n,\omega}`. -/
theorem IsHydroSubClosureFeasible.of_strict [NeZero T] {M : CascadeVPP N T Ω sOc}
    {n : Fin N} {ω : Fin Ω} {zH : HydroSubVar T (sOc n)}
    (hzH : M.IsHydroSubClosureFeasible n ω zH)
    (hStrict : M.SatisfiesStrictOperationalCurveUpper n ω zH) :
    M.IsHydroSubFeasible n ω zH := by
  rw [isHydroSubFeasible_def, satisfiesLocalHydroPlant_def]
  rcases hzH with ⟨hHead, hDyn, hRamp, hStep⟩
  refine ⟨hHead, hDyn, hRamp, fun t ↦ ?_⟩
  rcases hStep t with ⟨⟨hLo, _, hSum, hZ⟩, hBr, hTr, hMc, hP, hbBr, hbOc⟩
  dsimp only
  rw [satisfiesOperationalCurve_def]
  exact ⟨⟨hLo, hStrict t, hSum, hZ⟩, hBr, hTr, hMc, hP, hbBr, hbOc⟩

/-- Every closed-relaxation local hydropower schedule admits a strict-feasible schedule with
identical ADMM coupling coordinates `(qTrTildeUp, qBrTildeUp, qTrBar, qBrBar, pHTilde)`. -/
def HasStrictOperationalRecourse [NeZero T] (n : Fin N) (ω : Fin Ω) : Prop :=
  ∀ zH : HydroSubVar T (sOc n), M.IsHydroSubClosureFeasible n ω zH →
    ∃ zH' : HydroSubVar T (sOc n), M.IsHydroSubFeasible n ω zH' ∧
      zH'.qTrTildeUp = zH.qTrTildeUp ∧
      zH'.qBrTildeUp = zH.qBrTildeUp ∧
      zH'.qTrBar = zH.qTrBar ∧
      zH'.qBrBar = zH.qBrBar ∧
      zH'.pHTilde = zH.pHTilde

lemma hasStrictOperationalRecourse_def [NeZero T] (n : Fin N) (ω : Fin Ω) :
    M.HasStrictOperationalRecourse n ω ↔
      ∀ zH : HydroSubVar T (sOc n), M.IsHydroSubClosureFeasible n ω zH →
        ∃ zH' : HydroSubVar T (sOc n), M.IsHydroSubFeasible n ω zH' ∧
          zH'.qTrTildeUp = zH.qTrTildeUp ∧
          zH'.qBrTildeUp = zH.qBrTildeUp ∧
          zH'.qTrBar = zH.qTrBar ∧
          zH'.qBrBar = zH.qBrBar ∧
          zH'.pHTilde = zH.pHTilde := Iff.rfl

/-- If every closed-relaxation schedule already satisfies the strict upper Big-`M` operational-curve
inequalities, then `HasStrictOperationalRecourse` holds via the identity map. -/
theorem HasStrictOperationalRecourse.of_closure_imp_strict [NeZero T]
    {M : CascadeVPP N T Ω sOc} {n : Fin N} {ω : Fin Ω}
    (h : ∀ zH : HydroSubVar T (sOc n), M.IsHydroSubClosureFeasible n ω zH →
      M.SatisfiesStrictOperationalCurveUpper n ω zH) :
    M.HasStrictOperationalRecourse n ω :=
  fun zH hzH ↦ ⟨zH, hzH.of_strict (h zH hzH), rfl, rfl, rfl, rfl, rfl⟩

private lemma lin_add_sq_ge {a g ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    -(|a * g| + a ^ 2 / (2 * ρ)) ≤ a * x + (ρ / 2) * (x - g) ^ 2 := by
  have hId : a * x + (ρ / 2) * (x - g) ^ 2 =
      (ρ / 2) * (x - (g - a / ρ)) ^ 2 + a * g - a ^ 2 / (2 * ρ) := by
    have hρNe : ρ ≠ 0 := hρ.ne'
    field_simp
    ring
  have hSq : 0 ≤ (ρ / 2) * (x - (g - a / ρ)) ^ 2 := by positivity
  have hAbs : -|a * g| ≤ a * g := neg_abs_le _
  linarith

private lemma abs_le_of_lin_add_sq_le {a g ρ x B : ℝ} (hρ : 0 < ρ)
    (h : a * x + (ρ / 2) * (x - g) ^ 2 ≤ B) :
    |x| ≤ |g - a / ρ| + 2 * (|B| + |a * g| + a ^ 2 / (2 * ρ)) / ρ + 1 := by
  have hId : a * x + (ρ / 2) * (x - g) ^ 2 =
      (ρ / 2) * (x - (g - a / ρ)) ^ 2 + a * g - a ^ 2 / (2 * ρ) := by
    have hρNe : ρ ≠ 0 := hρ.ne'
    field_simp
    ring
  set R := 2 * (|B| + |a * g| + a ^ 2 / (2 * ρ)) / ρ
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hSqLe : (x - (g - a / ρ)) ^ 2 ≤ R := by
    have h1 : (ρ / 2) * (x - (g - a / ρ)) ^ 2 ≤ |B| + |a * g| + a ^ 2 / (2 * ρ) := by
      have hB : B ≤ |B| := le_abs_self B
      have hAg : -|a * g| ≤ a * g := neg_abs_le _
      linarith
    have h2 : (ρ / 2) * (x - (g - a / ρ)) ^ 2 ≤ (ρ / 2) * R := by
      have hEq : (ρ / 2) * R = |B| + |a * g| + a ^ 2 / (2 * ρ) := by
        dsimp only [R]
        have hρNe : ρ ≠ 0 := hρ.ne'
        field_simp
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hSqR1 : (x - (g - a / ρ)) ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
  have hAbsDiff : |x - (g - a / ρ)| ≤ R + 1 := by
    rw [← sq_abs] at hSqR1
    nlinarith [abs_nonneg (x - (g - a / ρ))]
  calc
    |x| = |(x - (g - a / ρ)) + (g - a / ρ)| := by ring_nf
    _ ≤ |x - (g - a / ρ)| + |g - a / ρ| := abs_add_le _ _
    _ ≤ |g - a / ρ| + R + 1 := by linarith

private lemma admmHydroSubObj_eq_sum
    (lam : DualMultiplier N T Ω) (ρ : ℝ) (zG : GlobalCouplingVar N T Ω)
    (n : Fin N) (ω : Fin Ω) (zH : HydroSubVar T (sOc n)) :
    admmHydroSubObj lam ρ zG n ω zH =
      ∑ t : Fin T,
        ((lam.tildeTrUp n ω t * zH.qTrTildeUp t +
            (ρ / 2) * (zH.qTrTildeUp t -
              (if _hn : 0 < n.val then
                zG.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
              else 0)) ^ 2) +
         (lam.tildeBrUp n ω t * zH.qBrTildeUp t +
            (ρ / 2) * (zH.qBrTildeUp t -
              (if _hn : 0 < n.val then
                zG.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
              else 0)) ^ 2) +
         (lam.barTr n ω t * zH.qTrBar t + (ρ / 2) * (zH.qTrBar t - zG.qTr n ω t) ^ 2) +
         (lam.barBr n ω t * zH.qBrBar t + (ρ / 2) * (zH.qBrBar t - zG.qBr n ω t) ^ 2) +
         (lam.tildeP n ω t * zH.pHTilde t + (ρ / 2) * (zH.pHTilde t - zG.pH n ω t) ^ 2)) := by
  rw [admmHydroSubObj_def]
  dsimp only
  rw [blockMaskMatrix_dualVec_dotProduct_local, Fintype.sum_prod_type]
  have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hu]
  simp only [Finset.mem_insert, Fin.isValue, Finset.mem_singleton, zero_ne_one,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    blockMaskMatrix_mulVec_apply, Pi.sub_apply]
  have h0 : (0 : Fin 6).val < 5 := by decide
  have h1 : (1 : Fin 6).val < 5 := by decide
  have h2 : (2 : Fin 6).val < 5 := by decide
  have h3 : (3 : Fin 6).val < 5 := by decide
  have h4 : (4 : Fin 6).val < 5 := by decide
  have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, localCopyVec_def, globalCouplingVec_def,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma exists_hydroUpstreamBound
    {ρ : ℝ} (hρ : 0 < ρ) (lam : DualMultiplier N T Ω) (zG : GlobalCouplingVar N T Ω)
    (n : Fin N) (ω : Fin Ω) (B : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ zH : HydroSubVar T (sOc n),
        admmHydroSubObj lam ρ zG n ω zH ≤ B →
        ∀ t : Fin T, |zH.qTrTildeUp t| ≤ R ∧ |zH.qBrTildeUp t| ≤ R := by
  let g0 : Fin T → ℝ := fun t ↦ if _hn : 0 < n.val then
    zG.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t else 0
  let g1 : Fin T → ℝ := fun t ↦ if _hn : 0 < n.val then
    zG.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t else 0
  let c : Fin T → ℝ := fun t ↦
    (|lam.tildeTrUp n ω t * g0 t| + lam.tildeTrUp n ω t ^ 2 / (2 * ρ)) +
    (|lam.tildeBrUp n ω t * g1 t| + lam.tildeBrUp n ω t ^ 2 / (2 * ρ)) +
    (|lam.barTr n ω t * zG.qTr n ω t| + lam.barTr n ω t ^ 2 / (2 * ρ)) +
    (|lam.barBr n ω t * zG.qBr n ω t| + lam.barBr n ω t ^ 2 / (2 * ρ)) +
    (|lam.tildeP n ω t * zG.pH n ω t| + lam.tildeP n ω t ^ 2 / (2 * ρ))
  have hcNonneg : ∀ t, 0 ≤ c t := fun t ↦ by
    dsimp only [c]
    positivity
  let B' : ℝ := B + 2 * ∑ s : Fin T, c s
  let R : ℝ := ∑ t : Fin T,
    ((|g0 t - lam.tildeTrUp n ω t / ρ| +
        2 * (|B'| + |lam.tildeTrUp n ω t * g0 t| + lam.tildeTrUp n ω t ^ 2 / (2 * ρ)) / ρ + 1) +
     (|g1 t - lam.tildeBrUp n ω t / ρ| +
        2 * (|B'| + |lam.tildeBrUp n ω t * g1 t| + lam.tildeBrUp n ω t ^ 2 / (2 * ρ)) / ρ + 1))
  refine ⟨R, Finset.sum_nonneg fun t _ ↦ by positivity, fun zH hObj t ↦ ?_⟩
  let f : Fin T → ℝ := fun s ↦
    (lam.tildeTrUp n ω s * zH.qTrTildeUp s + (ρ / 2) * (zH.qTrTildeUp s - g0 s) ^ 2) +
    (lam.tildeBrUp n ω s * zH.qBrTildeUp s + (ρ / 2) * (zH.qBrTildeUp s - g1 s) ^ 2) +
    (lam.barTr n ω s * zH.qTrBar s + (ρ / 2) * (zH.qTrBar s - zG.qTr n ω s) ^ 2) +
    (lam.barBr n ω s * zH.qBrBar s + (ρ / 2) * (zH.qBrBar s - zG.qBr n ω s) ^ 2) +
    (lam.tildeP n ω s * zH.pHTilde s + (ρ / 2) * (zH.pHTilde s - zG.pH n ω s) ^ 2)
  have hfGe : ∀ s, -c s ≤ f s := fun s ↦ by
    have h0 := lin_add_sq_ge (a := lam.tildeTrUp n ω s) (g := g0 s) hρ (zH.qTrTildeUp s)
    have h1 := lin_add_sq_ge (a := lam.tildeBrUp n ω s) (g := g1 s) hρ (zH.qBrTildeUp s)
    have h2 := lin_add_sq_ge (a := lam.barTr n ω s) (g := zG.qTr n ω s) hρ (zH.qTrBar s)
    have h3 := lin_add_sq_ge (a := lam.barBr n ω s) (g := zG.qBr n ω s) hρ (zH.qBrBar s)
    have h4 := lin_add_sq_ge (a := lam.tildeP n ω s) (g := zG.pH n ω s) hρ (zH.pHTilde s)
    dsimp only [c, f]
    linarith
  have hSumLe : ∑ s : Fin T, f s ≤ B := by
    rw [← admmHydroSubObj_eq_sum]
    exact hObj
  have hftLe : f t ≤ B + ∑ s : Fin T, c s := by
    have h1 : f t + ∑ s ∈ Finset.univ.erase t, (-c s) ≤ ∑ s : Fin T, f s := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t)]
      exact add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ hfGe s)
    have h2 : ∑ s ∈ Finset.univ.erase t, c s ≤ ∑ s : Fin T, c s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun s _ _ ↦ hcNonneg s
    rw [Finset.sum_neg_distrib] at h1
    linarith
  have hctLe : c t ≤ ∑ s : Fin T, c s :=
    Finset.single_le_sum (fun s _ ↦ hcNonneg s) (Finset.mem_univ t)
  have hTerm0Le :
      lam.tildeTrUp n ω t * zH.qTrTildeUp t + (ρ / 2) * (zH.qTrTildeUp t - g0 t) ^ 2 ≤ B' := by
    have h1 := lin_add_sq_ge (a := lam.tildeBrUp n ω t) (g := g1 t) hρ (zH.qBrTildeUp t)
    have h2 := lin_add_sq_ge (a := lam.barTr n ω t) (g := zG.qTr n ω t) hρ (zH.qTrBar t)
    have h3 := lin_add_sq_ge (a := lam.barBr n ω t) (g := zG.qBr n ω t) hρ (zH.qBrBar t)
    have h4 := lin_add_sq_ge (a := lam.tildeP n ω t) (g := zG.pH n ω t) hρ (zH.pHTilde t)
    have hc0 : 0 ≤ |lam.tildeTrUp n ω t * g0 t| + lam.tildeTrUp n ω t ^ 2 / (2 * ρ) := by
      positivity
    dsimp only [B', c, f] at hftLe hctLe ⊢
    linarith
  have hTerm1Le :
      lam.tildeBrUp n ω t * zH.qBrTildeUp t + (ρ / 2) * (zH.qBrTildeUp t - g1 t) ^ 2 ≤ B' := by
    have h0 := lin_add_sq_ge (a := lam.tildeTrUp n ω t) (g := g0 t) hρ (zH.qTrTildeUp t)
    have h2 := lin_add_sq_ge (a := lam.barTr n ω t) (g := zG.qTr n ω t) hρ (zH.qTrBar t)
    have h3 := lin_add_sq_ge (a := lam.barBr n ω t) (g := zG.qBr n ω t) hρ (zH.qBrBar t)
    have h4 := lin_add_sq_ge (a := lam.tildeP n ω t) (g := zG.pH n ω t) hρ (zH.pHTilde t)
    have hc1 : 0 ≤ |lam.tildeBrUp n ω t * g1 t| + lam.tildeBrUp n ω t ^ 2 / (2 * ρ) := by
      positivity
    dsimp only [B', c, f] at hftLe hctLe ⊢
    linarith
  have hb0 := abs_le_of_lin_add_sq_le hρ hTerm0Le
  have hb1 := abs_le_of_lin_add_sq_le hρ hTerm1Le
  have hSingle := Finset.single_le_sum
    (f := fun s : Fin T ↦
      (|g0 s - lam.tildeTrUp n ω s / ρ| +
          2 * (|B'| + |lam.tildeTrUp n ω s * g0 s| + lam.tildeTrUp n ω s ^ 2 / (2 * ρ)) / ρ + 1) +
       (|g1 s - lam.tildeBrUp n ω s / ρ| +
          2 * (|B'| + |lam.tildeBrUp n ω s * g1 s| + lam.tildeBrUp n ω s ^ 2 / (2 * ρ)) / ρ + 1))
    (fun s _ ↦ by positivity) (Finset.mem_univ t)
  exact ⟨by linarith [abs_nonneg (zH.qBrTildeUp t)], by linarith [abs_nonneg (zH.qTrTildeUp t)]⟩

private abbrev HydroCoord (T segCount : ℕ) :=
  (Fin T → Fin segCount → ℝ) × (Fin 8 → Fin T → ℝ)

private def toHydroCoord {T segCount : ℕ} (zH : HydroSubVar T segCount) :
    HydroCoord T segCount :=
  (zH.bOc, fun k ↦ match k with
    | 0 => zH.bBr
    | 1 => zH.h
    | 2 => zH.zFbl
    | 3 => zH.qTrBar
    | 4 => zH.qTrTildeUp
    | 5 => zH.qBrBar
    | 6 => zH.qBrTildeUp
    | 7 => zH.pHTilde)

private def ofHydroCoord {T segCount : ℕ} (c : HydroCoord T segCount) :
    HydroSubVar T segCount where
  bBr := c.2 0
  bOc := c.1
  h := c.2 1
  zFbl := c.2 2
  qTrBar := c.2 3
  qTrTildeUp := c.2 4
  qBrBar := c.2 5
  qBrTildeUp := c.2 6
  pHTilde := c.2 7

private def hydroCompactBox (n : Fin N) (ω : Fin Ω) (R : ℝ) :
    Set (HydroCoord T (sOc n)) :=
  let zBnd := (∑ i : Fin (sOc n), |M.zFblSegMin n i|) + ∑ i : Fin (sOc n), |M.zFblSegMax n i|
  (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
  (Set.univ.pi fun k : Fin 8 ↦ Set.univ.pi fun t : Fin T ↦ match k with
    | 0 => Set.Icc 0 1
    | 1 => Set.Icc (-(zBnd + |M.zTlr n|)) (zBnd + |M.zTlr n|)
    | 2 => Set.Icc (-zBnd) zBnd
    | 3 => Set.Icc (M.qTrMin n) (M.qTrMax n)
    | 4 => Set.Icc (-R) R
    | 5 => Set.Icc 0 M.mBr
    | 6 => Set.Icc (-R) R
    | 7 => Set.Icc 0 (M.pHMax n ω t))

private lemma isCompact_hydroCompactBox (n : Fin N) (ω : Fin Ω) (R : ℝ) :
    IsCompact (M.hydroCompactBox n ω R) := by
  dsimp only [hydroCompactBox]
  refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
  refine isCompact_univ_pi fun k ↦ isCompact_univ_pi fun _ ↦ ?_
  fin_cases k <;> exact isCompact_Icc

private lemma mem_hydroCompactBox [NeZero T] (hM : M.IsWellPosed)
    {n : Fin N} {ω : Fin Ω} {R : ℝ} {zH : HydroSubVar T (sOc n)}
    (hzH : M.IsHydroSubClosureFeasible n ω zH)
    (hUp : ∀ t : Fin T, |zH.qTrTildeUp t| ≤ R ∧ |zH.qBrTildeUp t| ≤ R) :
    toHydroCoord zH ∈ M.hydroCompactBox n ω R := by
  rcases hzH with ⟨hHead, _, _, hStep⟩
  have hZFbl : ∀ t, |zH.zFbl t| ≤
      (∑ i : Fin (sOc n), |M.zFblSegMin n i|) + ∑ i : Fin (sOc n), |M.zFblSegMax n i| := by
    intro t
    rcases (hStep t).1 with ⟨_, _, _, hZLo, hZHi⟩
    have hLo : -(∑ i : Fin (sOc n), |M.zFblSegMin n i|) ≤
        ∑ i : Fin (sOc n), M.zFblSegMin n i * zH.bOc t i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := ((hStep t).2.2.2.2.2.2 i).mem_Icc
      have h1 : -(|M.zFblSegMin n i| * zH.bOc t i) ≤ M.zFblSegMin n i * zH.bOc t i := by
        nlinarith [neg_abs_le (M.zFblSegMin n i), hb.1]
      have h2 : |M.zFblSegMin n i| * zH.bOc t i ≤ |M.zFblSegMin n i| := by
        nlinarith [abs_nonneg (M.zFblSegMin n i), hb.2]
      linarith
    have hHi : ∑ i : Fin (sOc n), M.zFblSegMax n i * zH.bOc t i ≤
        ∑ i : Fin (sOc n), |M.zFblSegMax n i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := ((hStep t).2.2.2.2.2.2 i).mem_Icc
      have h1 : M.zFblSegMax n i * zH.bOc t i ≤ |M.zFblSegMax n i| * zH.bOc t i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hb.1
      have h2 : |M.zFblSegMax n i| * zH.bOc t i ≤ |M.zFblSegMax n i| := by
        nlinarith [abs_nonneg (M.zFblSegMax n i), hb.2]
      linarith
    have hSumMin0 : 0 ≤ ∑ i : Fin (sOc n), |M.zFblSegMin n i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hSumMax0 : 0 ≤ ∑ i : Fin (sOc n), |M.zFblSegMax n i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun t _ i _ ↦ ((hStep t).2.2.2.2.2.2 i).mem_Icc, fun k _ t _ ↦ ?_⟩
  fin_cases k
  · exact ((hStep t).2.2.2.2.2.1).mem_Icc
  · refine abs_le.mp ?_
    calc
      |zH.h t| = |zH.zFbl t - M.zTlr n| := by rw [hHead t]
      _ ≤ |zH.zFbl t| + |M.zTlr n| := abs_sub _ _
      _ ≤ _ := add_le_add (hZFbl t) le_rfl
  · exact abs_le.mp (hZFbl t)
  · exact (satisfiesTurbineBounds_def _ _ _).mp (hStep t).2.2.1
  · exact abs_le.mp (hUp t).1
  · dsimp only [toHydroCoord]
    have hBr := (hStep t).2.1
    rw [satisfiesBarrageSafety_def] at hBr
    rcases hBr with ⟨hBrLo, hBrHi, _⟩
    have hb := ((hStep t).2.2.2.2.2.1).mem_Icc
    exact ⟨by nlinarith [hM.qBrMin_nonneg n, hb.1], by nlinarith [hM.mBr_nonneg, hb.2]⟩
  · exact abs_le.mp (hUp t).2
  · exact (satisfiesPowerLimits_def _ _ _ _ _).mp (hStep t).2.2.2.2.1

private lemma continuous_localInflow_coord (n : Fin N) (ω : Fin Ω) (t : Fin T) :
    Continuous fun c : HydroCoord T (sOc n) ↦
      M.localInflow (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qBrTildeUp)
        (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qTrTildeUp) n ω t := by
  simp_rw [localInflow_def, delayedUpstreamBr_def, delayedUpstreamTr_def]
  dsimp only [ofHydroCoord]
  by_cases hn : 0 < n.val <;> simp only [hn, ↓reduceDIte]
  · by_cases h1 : M.tauBr n ≤ t.val <;> by_cases h2 : M.tauTr n ≤ t.val <;>
      simp only [h1, h2, ↓reduceDIte] <;> fun_prop
  · fun_prop

private lemma isClosed_hydroClosureFeasibleCoord [NeZero T] (n : Fin N) (ω : Fin Ω) :
    IsClosed {c : HydroCoord T (sOc n) |
      M.IsHydroSubClosureFeasible n ω (ofHydroCoord (T := T) (segCount := sOc n) c)} := by
  have h1 : IsClosed {c : HydroCoord T (sOc n) |
      ∀ t : Fin T,
        (ofHydroCoord (T := T) (segCount := sOc n) c).h t =
          (ofHydroCoord (T := T) (segCount := sOc n) c).zFbl t - M.zTlr n} := by
    refine isClosed_forall fun t ↦ ?_
    dsimp only [ofHydroCoord]
    exact isClosed_eq_of_cont (by fun_prop) (by fun_prop)
  have h2 : IsClosed {c : HydroCoord T (sOc n) |
      M.SatisfiesForebayDynamics
        (fun t ↦ M.localInflow
          (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qBrTildeUp)
          (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qTrTildeUp) n ω t)
        (fun t ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qBrBar t +
          (ofHydroCoord (T := T) (segCount := sOc n) c).qTrBar t)
        (ofHydroCoord (T := T) (segCount := sOc n) c).zFbl n ω} := by
    simp_rw [satisfiesForebayDynamics_def]
    refine isClosed_and (isClosed_forall (α := HydroCoord T (sOc n)) fun t : Fin T ↦ ?_) ?_
    · have hPrevCont : Continuous fun c : HydroCoord T (sOc n) ↦
          if _ht : t.val = 0 then M.zFblInit n
          else (ofHydroCoord (T := T) (segCount := sOc n) c).zFbl
            ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
        dsimp only [ofHydroCoord]
        by_cases ht : t.val = 0 <;> simp only [ht, ↓reduceDIte] <;> fun_prop
      have hInCont := M.continuous_localInflow_coord n ω t
      dsimp only [ofHydroCoord]
      exact isClosed_eq_of_cont (by fun_prop) (by fun_prop)
    · dsimp only [ofHydroCoord]
      have hEnd : Continuous fun c : HydroCoord T (sOc n) ↦
          c.2 2 ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ := by fun_prop
      exact isClosed_eq_of_cont hEnd continuous_const
  have h3 : IsClosed {c : HydroCoord T (sOc n) |
      M.SatisfiesRampLimit
        (ofHydroCoord (T := T) (segCount := sOc n) c).qTrBar n ω} := by
    simp_rw [satisfiesRampLimit_def]
    refine isClosed_forall fun t ↦ ?_
    have hPrevCont : Continuous fun c : HydroCoord T (sOc n) ↦
        if _ht : t.val = 0 then M.qTrInit n ω
        else (ofHydroCoord (T := T) (segCount := sOc n) c).qTrBar
          ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
      dsimp only [ofHydroCoord]
      by_cases ht : t.val = 0 <;> simp only [ht, ↓reduceDIte] <;> fun_prop
    dsimp only [ofHydroCoord]
    exact (isClosed_le_of_cont (by fun_prop) continuous_const).inter
      (isClosed_le_of_cont (by fun_prop) continuous_const)
  have h4 : IsClosed {c : HydroCoord T (sOc n) |
      ∀ t : Fin T,
        let qInVal := M.localInflow
          (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qBrTildeUp)
          (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qTrTildeUp) n ω t
        let hVal := (ofHydroCoord (T := T) (segCount := sOc n) c).zFbl t - M.zTlr n
        M.SatisfiesOperationalCurveClosed n qInVal
          ((ofHydroCoord (T := T) (segCount := sOc n) c).zFbl t)
          ((ofHydroCoord (T := T) (segCount := sOc n) c).bOc t) ∧
        M.SatisfiesBarrageSafety n
          ((ofHydroCoord (T := T) (segCount := sOc n) c).qBrBar t)
          ((ofHydroCoord (T := T) (segCount := sOc n) c).zFbl t)
          ((ofHydroCoord (T := T) (segCount := sOc n) c).bBr t)
          ((ofHydroCoord (T := T) (segCount := sOc n) c).bOc t) ∧
        M.SatisfiesTurbineBounds
          ((ofHydroCoord (T := T) (segCount := sOc n) c).qTrBar t) n ∧
        M.SatisfiesMcCormickHydro
          ((ofHydroCoord (T := T) (segCount := sOc n) c).pHTilde t)
          ((ofHydroCoord (T := T) (segCount := sOc n) c).qTrBar t) hVal n ∧
        M.SatisfiesPowerLimits
          ((ofHydroCoord (T := T) (segCount := sOc n) c).pHTilde t) n ω t ∧
        Optimization.IsBinary ((ofHydroCoord (T := T) (segCount := sOc n) c).bBr t) ∧
        (∀ i : Fin (sOc n),
          Optimization.IsBinary ((ofHydroCoord (T := T) (segCount := sOc n) c).bOc t i))} := by
    refine isClosed_forall fun t ↦ ?_
    have hInCont := M.continuous_localInflow_coord n ω t
    dsimp only [ofHydroCoord]
    have hOc : IsClosed {c : HydroCoord T (sOc n) |
        M.SatisfiesOperationalCurveClosed n
          (M.localInflow
            (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qBrTildeUp)
            (fun _ ↦ (ofHydroCoord (T := T) (segCount := sOc n) c).qTrTildeUp) n ω t)
          (c.2 2 t) (c.1 t)} := by
      refine (isClosed_forall fun i ↦ isClosed_le_of_cont (by fun_prop) hInCont).inter
        ((isClosed_forall fun i ↦ isClosed_le_of_cont hInCont (by fun_prop)).inter
        ((isClosed_eq_of_cont (by fun_prop) continuous_const).inter
        ((isClosed_le_of_cont (by fun_prop) (by fun_prop)).inter
          (isClosed_le_of_cont (by fun_prop) (by fun_prop)))))
    have hBr : IsClosed {c : HydroCoord T (sOc n) |
        M.SatisfiesBarrageSafety n (c.2 5 t) (c.2 2 t) (c.2 0 t) (c.1 t)} := by
      simp_rw [satisfiesBarrageSafety_def]
      exact (isClosed_le_of_cont (by fun_prop) (by fun_prop)).inter
        ((isClosed_le_of_cont (by fun_prop) (by fun_prop)).inter
          (isClosed_le_of_cont (by fun_prop) (by fun_prop)))
    have hTr : IsClosed {c : HydroCoord T (sOc n) | M.SatisfiesTurbineBounds (c.2 3 t) n} := by
      simp_rw [satisfiesTurbineBounds_def]
      exact (isClosed_le_of_cont continuous_const (by fun_prop)).inter
        (isClosed_le_of_cont (by fun_prop) continuous_const)
    have hMc : IsClosed {c : HydroCoord T (sOc n) |
        M.SatisfiesMcCormickHydro (c.2 7 t) (c.2 3 t) (c.2 2 t - M.zTlr n) n} := by
      simp_rw [satisfiesMcCormickHydro_def]
      exact (isClosed_le_of_cont (by fun_prop) (by fun_prop)).inter
        ((isClosed_le_of_cont (by fun_prop) (by fun_prop)).inter
        ((isClosed_le_of_cont (by fun_prop) (by fun_prop)).inter
          (isClosed_le_of_cont (by fun_prop) (by fun_prop))))
    have hP : IsClosed {c : HydroCoord T (sOc n) | M.SatisfiesPowerLimits (c.2 7 t) n ω t} := by
      simp_rw [satisfiesPowerLimits_def]
      exact (isClosed_le_of_cont continuous_const (by fun_prop)).inter
        (isClosed_le_of_cont (by fun_prop) continuous_const)
    have hBin : IsClosed {c : HydroCoord T (sOc n) |
        Optimization.IsBinary (c.2 0 t) ∧ ∀ i : Fin (sOc n), Optimization.IsBinary (c.1 t i)} :=
      (isClosed_isBinary (by fun_prop)).inter
        (isClosed_forall fun i ↦ isClosed_isBinary (by fun_prop))
    exact hOc.inter (hBr.inter (hTr.inter (hMc.inter (hP.inter hBin))))
  exact h1.inter (h2.inter (h3.inter h4))

private lemma continuous_admmHydroSubObj_coord
    (lam : DualMultiplier N T Ω) (ρ : ℝ) (zG : GlobalCouplingVar N T Ω)
    (n : Fin N) (ω : Fin Ω) :
    Continuous fun c : HydroCoord T (sOc n) ↦
      admmHydroSubObj lam ρ zG n ω (ofHydroCoord (T := T) (segCount := sOc n) c) := by
  have heq : (fun c : HydroCoord T (sOc n) ↦
      admmHydroSubObj lam ρ zG n ω (ofHydroCoord (T := T) (segCount := sOc n) c)) =
      fun c ↦ ∑ t : Fin T,
        ((lam.tildeTrUp n ω t * c.2 4 t +
            (ρ / 2) * (c.2 4 t -
              (if _hn : 0 < n.val then
                zG.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
              else 0)) ^ 2) +
         (lam.tildeBrUp n ω t * c.2 6 t +
            (ρ / 2) * (c.2 6 t -
              (if _hn : 0 < n.val then
                zG.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
              else 0)) ^ 2) +
         (lam.barTr n ω t * c.2 3 t + (ρ / 2) * (c.2 3 t - zG.qTr n ω t) ^ 2) +
         (lam.barBr n ω t * c.2 5 t + (ρ / 2) * (c.2 5 t - zG.qBr n ω t) ^ 2) +
         (lam.tildeP n ω t * c.2 7 t + (ρ / 2) * (c.2 7 t - zG.pH n ω t) ^ 2)) :=
    funext fun c ↦ admmHydroSubObj_eq_sum lam ρ zG n ω (ofHydroCoord c)
  rw [heq]
  fun_prop

/-- Existence of a minimizer for the local hydropower ADMM subproblem over the closed-segment
relaxation `\overline{\Gamma}_{n,\omega}` whenever `ρ > 0` and `\overline{\Gamma}_{n,\omega}` is
nonempty. -/
theorem exists_isMinOn_admmHydroSubObj_closure [NeZero T]
    (hM : M.IsWellPosed) {n : Fin N} {ω : Fin Ω}
    (hNonempty : ∃ zH : HydroSubVar T (sOc n), M.IsHydroSubClosureFeasible n ω zH)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : DualMultiplier N T Ω) (zG : GlobalCouplingVar N T Ω) :
    ∃ zH : HydroSubVar T (sOc n),
      M.IsHydroSubClosureFeasible n ω zH ∧
      IsMinOn (admmHydroSubObj lam ρ zG n ω)
        {zH' | M.IsHydroSubClosureFeasible n ω zH'} zH := by
  obtain ⟨zH₀, hzH₀⟩ := hNonempty
  let B := admmHydroSubObj lam ρ zG n ω zH₀
  obtain ⟨R, _, hR⟩ := exists_hydroUpstreamBound hρ lam zG n ω B
  let S : Set (HydroCoord T (sOc n)) :=
    M.hydroCompactBox n ω R ∩
      ({c | M.IsHydroSubClosureFeasible n ω (ofHydroCoord (T := T) (segCount := sOc n) c)} ∩
        {c | admmHydroSubObj lam ρ zG n ω (ofHydroCoord (T := T) (segCount := sOc n) c) ≤ B})
  have hSCompact : IsCompact S :=
    (M.isCompact_hydroCompactBox n ω R).inter_right
      ((M.isClosed_hydroClosureFeasibleCoord n ω).inter
        (isClosed_le_of_cont (continuous_admmHydroSubObj_coord lam ρ zG n ω) continuous_const))
  have hBRefl : admmHydroSubObj lam ρ zG n ω zH₀ ≤ B := le_rfl
  have hSNonempty : S.Nonempty :=
    ⟨toHydroCoord zH₀, M.mem_hydroCompactBox hM hzH₀ (hR zH₀ hBRefl), hzH₀, hBRefl⟩
  obtain ⟨cStar, hcStarMem, hcStarMin⟩ :=
    hSCompact.exists_isMinOn hSNonempty
      (continuous_admmHydroSubObj_coord lam ρ zG n ω).continuousOn
  refine ⟨ofHydroCoord cStar, hcStarMem.2.1, ?_⟩
  intro zH' hzH'
  by_cases hLe : admmHydroSubObj lam ρ zG n ω zH' ≤ B
  · exact hcStarMin ⟨M.mem_hydroCompactBox hM hzH' (hR zH' hLe), hzH', hLe⟩
  · push Not at hLe
    exact hcStarMem.2.2.trans hLe.le

/-- Existence of a minimizer for the local hydropower ADMM subproblem over `\Gamma_{n,\omega}`
whenever `ρ > 0`, `\Gamma_{n,\omega}` is nonempty, and strict operational recourse holds. -/
theorem exists_isMinOn_admmHydroSubObj [NeZero T]
    (hM : M.IsWellPosed) {n : Fin N} {ω : Fin Ω}
    (hNonempty : ∃ zH : HydroSubVar T (sOc n), M.IsHydroSubFeasible n ω zH)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : DualMultiplier N T Ω) (zG : GlobalCouplingVar N T Ω)
    (hRec : M.HasStrictOperationalRecourse n ω) :
    ∃ zH : HydroSubVar T (sOc n),
      M.IsHydroSubFeasible n ω zH ∧
      IsMinOn (admmHydroSubObj lam ρ zG n ω)
        {zH' | M.IsHydroSubFeasible n ω zH'} zH := by
  obtain ⟨zH₀, hzH₀⟩ := hNonempty
  obtain ⟨zHStar, hzHStarCl, hzHStarMin⟩ :=
    M.exists_isMinOn_admmHydroSubObj_closure hM ⟨zH₀, hzH₀.toClosure⟩ hρ lam zG
  obtain ⟨zH', hzH'Feas, hqTrUp, hqBrUp, hqTrBar, hqBrBar, hpHTilde⟩ :=
    hRec zHStar hzHStarCl
  have hObjEq : admmHydroSubObj lam ρ zG n ω zH' = admmHydroSubObj lam ρ zG n ω zHStar := by
    rw [admmHydroSubObj_eq_sum, admmHydroSubObj_eq_sum,
      hqTrUp, hqBrUp, hqTrBar, hqBrBar, hpHTilde]
  refine ⟨zH', hzH'Feas, ?_⟩
  intro zH'' hzH''
  rw [hObjEq]
  exact hzHStarMin hzH''.toClosure

end HydroSubproblemExistence

section AdmmStepAndTrajectoryExistence

/-- Existence of a full ADMM Step I primal update `(zBNext, zHNext)` for any positive penalty
`ρ > 0` whenever the balancing and local hydropower subproblems are nonempty and strict
operational recourse holds. -/
theorem exists_isAdmmStepI [NeZero T]
    (hM : M.IsWellPosed)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t)
    (hNonemptyB : ∃ zB : BalancingVar N T Ω, M.IsBalancingFeasible zB)
    (hNonemptyH : ∀ n ω, ∃ zH : HydroSubVar T (sOc n), M.IsHydroSubFeasible n ω zH)
    {ρ : ℝ} (hρ : 0 < ρ) (lamk : DualMultiplier N T Ω) (zGk : GlobalCouplingVar N T Ω)
    (hRec : ∀ n ω, M.HasStrictOperationalRecourse n ω) :
    ∃ (zBNext : BalancingVar N T Ω)
      (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)),
      M.IsAdmmStepI ρ lamk zGk zBNext zHNext := by
  obtain ⟨zBNext, hzBFeas, hzBMin⟩ :=
    M.exists_isMinOn_admmBalancingSubObj hM.prob_nonneg hPrices hNonemptyB lamk ρ zGk
  have hexH : ∀ (n : Fin N) (ω : Fin Ω),
      ∃ zH : HydroSubVar T (sOc n),
        M.IsHydroSubFeasible n ω zH ∧
        IsMinOn (admmHydroSubObj lamk ρ zGk n ω)
          {zH' | M.IsHydroSubFeasible n ω zH'} zH :=
    fun n ω ↦ M.exists_isMinOn_admmHydroSubObj hM (hNonemptyH n ω) hρ lamk zGk (hRec n ω)
  let zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n) :=
    fun n ω ↦ Classical.choose (hexH n ω)
  refine ⟨zBNext, zHNext, ?_⟩
  rw [isAdmmStepI_def]
  exact ⟨hzBFeas, hzBMin, fun n ω ↦ Classical.choose_spec (hexH n ω)⟩

/-- Recursive existence of an infinite consensus ADMM trajectory `(zB, zH, zG, lam)` starting
from arbitrary initial global coupling variables `zG₀` and dual multipliers `lam₀`, given a
feasible centralized schedule, positive penalty parameters `ρ k > 0`, and strict operational
recourse. -/
theorem exists_isAdmmTrajectory [NeZero T]
    (hM : M.IsWellPosed)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t)
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k)
    (zG₀ : GlobalCouplingVar N T Ω) (lam₀ : DualMultiplier N T Ω)
    (hRec : ∀ n ω, M.HasStrictOperationalRecourse n ω) :
    ∃ (zB : ℕ → BalancingVar N T Ω)
      (zH : ℕ → ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n))
      (zG : ℕ → GlobalCouplingVar N T Ω)
      (lam : ℕ → DualMultiplier N T Ω),
      zG 0 = zG₀ ∧ lam 0 = lam₀ ∧ M.IsAdmmTrajectory ρ zB zH zG lam := by
  obtain ⟨z₀, hz₀⟩ := hFeas
  have hd₀ := hz₀.toDecomposed
  rw [isDecomposedFeasible_def] at hd₀
  have hNonemptyB : ∃ zB : BalancingVar N T Ω, M.IsBalancingFeasible zB :=
    ⟨(M.toDecomposed z₀).1, hd₀.1⟩
  have hNonemptyH : ∀ n ω, ∃ zH : HydroSubVar T (sOc n), M.IsHydroSubFeasible n ω zH :=
    fun n ω ↦ ⟨(M.toDecomposed z₀).2.1 n ω, hd₀.2.1 n ω⟩
  let State :=
    BalancingVar N T Ω × (∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) ×
      GlobalCouplingVar N T Ω × DualMultiplier N T Ω
  have hStep : ∀ (k : ℕ) (s : State),
      ∃ (zBNext : BalancingVar N T Ω)
        (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)),
        M.IsAdmmStepI (ρ k) s.2.2.2 s.2.2.1 zBNext zHNext :=
    fun k s ↦ M.exists_isAdmmStepI hM hPrices hNonemptyB hNonemptyH (hρ k) s.2.2.2 s.2.2.1 hRec
  let nextState : ℕ → State → State := fun k s ↦
    let zBNext := Classical.choose (hStep k s)
    let zHNext := Classical.choose (Classical.choose_spec (hStep k s))
    let zGNext := admmStepII zBNext zHNext
    let lamNext := admmStepIII s.2.2.2 (ρ k) zBNext zHNext zGNext
    (zBNext, zHNext, zGNext, lamNext)
  let traj : ℕ → State :=
    Nat.rec ((M.toDecomposed z₀).1, (M.toDecomposed z₀).2.1, zG₀, lam₀) nextState
  refine ⟨fun k ↦ (traj k).1, fun k ↦ (traj k).2.1, fun k ↦ (traj k).2.2.1,
    fun k ↦ (traj k).2.2.2, rfl, rfl, ?_⟩
  rw [isAdmmTrajectory_def]
  intro k
  have hSpec := Classical.choose_spec (Classical.choose_spec (hStep k (traj k)))
  exact ⟨hρ k, hSpec, rfl, rfl⟩

/-- Boundedness below of `dualHydroSubObj` on `\Gamma_{n,\omega}` whenever the upstream inflow
dual multipliers `tildeTrUp` and `tildeBrUp` vanish at `(n, ω)`. -/
theorem bddBelow_dualHydroSubObj_of_zero_up [NeZero T]
    (hM : M.IsWellPosed) {n : Fin N} {ω : Fin Ω} {lam : DualMultiplier N T Ω}
    (hTrUp : ∀ t : Fin T, lam.tildeTrUp n ω t = 0)
    (hBrUp : ∀ t : Fin T, lam.tildeBrUp n ω t = 0) :
    BddBelow {val : ℝ | ∃ zH' : HydroSubVar T (sOc n),
      M.IsHydroSubFeasible n ω zH' ∧ val = dualHydroSubObj lam n ω zH'} := by
  refine ⟨∑ t : Fin T,
      -(|lam.barTr n ω t| * max |M.qTrMin n| |M.qTrMax n| +
        |lam.barBr n ω t| * M.mBr +
        |lam.tildeP n ω t| * M.pHMax n ω t), ?_⟩
  rintro val ⟨zH', hzH', rfl⟩
  rw [dualHydroSubObj_def, blockMaskMatrix_dualVec_dotProduct_local]
  rw [isHydroSubFeasible_def, satisfiesLocalHydroPlant_def] at hzH'
  rcases hzH' with ⟨_, _, _, hStep⟩
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rcases hStep t with ⟨_, hBr, hTr, _, hP, hbBr, _⟩
  rw [satisfiesBarrageSafety_def] at hBr
  rw [satisfiesTurbineBounds_def] at hTr
  rw [satisfiesPowerLimits_def] at hP
  have hAbsTr : |zH'.qTrBar t| ≤ max |M.qTrMin n| |M.qTrMax n| :=
    abs_le.mpr
      ⟨by linarith [neg_abs_le (M.qTrMin n), le_max_left |M.qTrMin n| |M.qTrMax n|, hTr.1],
       by linarith [le_abs_self (M.qTrMax n), le_max_right |M.qTrMin n| |M.qTrMax n|, hTr.2]⟩
  have hTrTerm :
      -(|lam.barTr n ω t| * max |M.qTrMin n| |M.qTrMax n|) ≤ lam.barTr n ω t * zH'.qTrBar t := by
    have h1 : -(|lam.barTr n ω t| * |zH'.qTrBar t|) ≤ lam.barTr n ω t * zH'.qTrBar t := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h2 : |lam.barTr n ω t| * |zH'.qTrBar t| ≤
        |lam.barTr n ω t| * max |M.qTrMin n| |M.qTrMax n| :=
      mul_le_mul_of_nonneg_left hAbsTr (abs_nonneg _)
    linarith
  have hbIcc := hbBr.mem_Icc
  have hBrNonneg : 0 ≤ zH'.qBrBar t := by nlinarith [hM.qBrMin_nonneg n, hbIcc.1, hBr.1]
  have hBrLe : zH'.qBrBar t ≤ M.mBr := by nlinarith [hM.mBr_nonneg, hbIcc.2, hBr.2.1]
  have hAbsBr : |zH'.qBrBar t| ≤ M.mBr := by
    rw [abs_of_nonneg hBrNonneg]
    exact hBrLe
  have hBrTerm : -(|lam.barBr n ω t| * M.mBr) ≤ lam.barBr n ω t * zH'.qBrBar t := by
    have h1 : -(|lam.barBr n ω t| * |zH'.qBrBar t|) ≤ lam.barBr n ω t * zH'.qBrBar t := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h2 : |lam.barBr n ω t| * |zH'.qBrBar t| ≤ |lam.barBr n ω t| * M.mBr :=
      mul_le_mul_of_nonneg_left hAbsBr (abs_nonneg _)
    linarith
  have hAbsP : |zH'.pHTilde t| ≤ M.pHMax n ω t := by
    rw [abs_of_nonneg hP.1]
    exact hP.2
  have hPTerm : -(|lam.tildeP n ω t| * M.pHMax n ω t) ≤ lam.tildeP n ω t * zH'.pHTilde t := by
    have h1 : -(|lam.tildeP n ω t| * |zH'.pHTilde t|) ≤ lam.tildeP n ω t * zH'.pHTilde t := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h2 : |lam.tildeP n ω t| * |zH'.pHTilde t| ≤ |lam.tildeP n ω t| * M.pHMax n ω t :=
      mul_le_mul_of_nonneg_left hAbsP (abs_nonneg _)
    linarith
  rw [hTrUp t, hBrUp t, zero_mul, zero_mul]
  linarith

/-- Recursive existence of an ADMM trajectory initialized at `\boldsymbol{\lambda}_0 = 0`,
guaranteeing pointwise dual balance and a valid extended-real lower bound
`D(\boldsymbol{\lambda}_k) ≤ (J^\star : EReal)` unconditionally at every iteration `k`. -/
theorem exists_isAdmmTrajectory_with_valid_dualLowerBound [NeZero N] [NeZero T]
    (hM : M.IsWellPosed)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t)
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    (hRec : ∀ n ω, M.HasStrictOperationalRecourse n ω)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k)
    (zG₀ : GlobalCouplingVar N T Ω) :
    ∃ (zB : ℕ → BalancingVar N T Ω)
      (zH : ℕ → ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n))
      (zG : ℕ → GlobalCouplingVar N T Ω)
      (lam : ℕ → DualMultiplier N T Ω),
      zG 0 = zG₀ ∧
      lam 0 =
        { tildeTrUp := 0, tildeBrUp := 0, barTr := 0, barBr := 0,
          tildeP := 0, barP := 0 } ∧
      M.IsAdmmTrajectory ρ zB zH zG lam ∧
      (∀ k : ℕ, IsPointwiseDualBalanced (N := N) (lam k)) ∧
      (∀ k : ℕ, M.dualLowerBound (lam k) ≤ (M.centralizedOptVal : EReal)) := by
  let lam₀ : DualMultiplier N T Ω :=
    { tildeTrUp := 0, tildeBrUp := 0, barTr := 0, barBr := 0, tildeP := 0, barP := 0 }
  obtain ⟨zB, zH, zG, lam, hzG0, hlam0, hTraj⟩ :=
    M.exists_isAdmmTrajectory hM hPrices hFeas ρ hρ zG₀ lam₀ hRec
  have hInit : IsPointwiseDualBalanced (N := N) (lam 0) := by
    rw [hlam0]
    exact isPointwiseDualBalanced_zero
  refine ⟨zB, zH, zG, lam, hzG0, hlam0, hTraj,
    fun k ↦ hTraj.isPointwiseDualBalanced M hInit k, fun k ↦ ?_⟩
  exact M.dualLowerBound_le_centralizedOptVal_of_admm hM.prob_nonneg hFeas hTraj hInit k

/-- Unconditional single-plant (`N = 1`) ADMM trajectory existence initialized at
`\boldsymbol{\lambda}_0 = 0`, guaranteeing pointwise dual balance, finiteness of
`D(\boldsymbol{\lambda}_k)`, and both extended-real and real-valued dual lower bounds at every
iteration. -/
theorem exists_isAdmmTrajectory_with_valid_dualLowerBound_single_plant {T Ω : ℕ} [NeZero T]
    {sOc : Fin 1 → ℕ} (M1 : CascadeVPP 1 T Ω sOc)
    (hM : M1.IsWellPosed)
    (hPrices : ∀ ω t, M1.piEDown ω t ≤ M1.piE ω t ∧ M1.piE ω t ≤ M1.piEUp ω t)
    (hFeas : ∃ z : CentralizedVar 1 T Ω sOc, M1.IsCentralizedFeasible z)
    (hRec : ∀ n ω, M1.HasStrictOperationalRecourse n ω)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k)
    (zG₀ : GlobalCouplingVar 1 T Ω) :
    ∃ (zB : ℕ → BalancingVar 1 T Ω)
      (zH : ℕ → ∀ n : Fin 1, Fin Ω → HydroSubVar T (sOc n))
      (zG : ℕ → GlobalCouplingVar 1 T Ω)
      (lam : ℕ → DualMultiplier 1 T Ω),
      zG 0 = zG₀ ∧
      lam 0 =
        { tildeTrUp := 0, tildeBrUp := 0, barTr := 0, barBr := 0,
          tildeP := 0, barP := 0 } ∧
      M1.IsAdmmTrajectory ρ zB zH zG lam ∧
      (∀ k : ℕ, IsPointwiseDualBalanced (N := 1) (lam k)) ∧
      (∀ k : ℕ, M1.dualLowerBound (lam k) ≠ ⊥ ∧ M1.dualLowerBound (lam k) ≠ ⊤) ∧
      (∀ k : ℕ, M1.dualLowerBound (lam k) ≤ (M1.centralizedOptVal : EReal)) ∧
      (∀ k : ℕ, (M1.dualLowerBound (lam k)).toReal ≤ M1.centralizedOptVal) := by
  obtain ⟨zB, zH, zG, lam, hzG0, hlam0, hTraj, hBal, hDual⟩ :=
    M1.exists_isAdmmTrajectory_with_valid_dualLowerBound hM hPrices hFeas hRec ρ hρ zG₀
  have hFin : ∀ k : ℕ, M1.dualLowerBound (lam k) ≠ ⊥ ∧ M1.dualLowerBound (lam k) ≠ ⊤ := by
    intro k
    refine ⟨?_, M1.dualLowerBound_ne_top_of_nonempty hM.prob_nonneg hFeas (lam k)⟩
    refine M1.dualLowerBound_ne_bot_of_bddBelow hM.prob_nonneg
      (M1.bddBelow_dualBalancingObj hM.prob_nonneg hPrices (lam k)) fun n ω ↦ ?_
    fin_cases n
    have hZero := (isPointwiseDualBalanced_def (N := 1) (lam k)).mp (hBal k)
    exact M1.bddBelow_dualHydroSubObj_of_zero_up hM
      (fun t ↦ (hZero.1 ω t).1) (fun t ↦ (hZero.1 ω t).2)
  refine ⟨zB, zH, zG, lam, hzG0, hlam0, hTraj, hBal, hFin, hDual, fun k ↦ ?_⟩
  exact M1.dualLowerBound_toReal_le_centralizedOptVal hM.prob_nonneg hFeas (hBal k) (hFin k).1

end AdmmStepAndTrajectoryExistence

end CascadeVPP

end Papers.arxiv_2511_05418
