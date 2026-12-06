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

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.ExactOneCompartmentNumerical

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Frontier Geometry, Lagrangian Duality, and Parameter Monotonicity

Section 6 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `feasibleOutcomeSet`, `isCompact_feasibleOutcomeSet`, `frontier_attained_pure_finiteSwitches`,
  `frontier_antitone`, `finiteMenu_frontier_nonconvex_witness`: compactness, pure finite-switch
  attainment, antitonicity, and finite-menu nonconvexity witness (`prop:frontier`).
* `frontierCappedValue`, `frontierScalarValue`, `frontierDualValue`,
  `frontier_scalar_cap_conjugacy`, `frontierDual_le_capped`,
  `lowerSemicontinuousOn_frontierDualValue`, `convexOn_frontierDualValue`,
  `antitoneOn_frontierDualValue`, `frontierDualValue_greatest`, `frontierDual_eq_capped_iff`,
  `frontierDual_lottery_recovery`: scalar-cap conjugacy, closed convexified frontier, exact
  recovery criterion, and lottery gap characterization (`thm:frontier-duality`,
  `eq:scalar-cap-conjugacy`).
* `holdFlow_le_of_inertFrac_le`, `holdRunningRisk_le_of_inertFrac_le`: inert fraction ordering
  during holds (`lem:inert`).
* `scalarInf_mono_eta`, `holdFlow_antitone_w`, `scalarInf_antitone_w_of_frozen_gas`,
  `hasDerivAt_endDepth_w`: monotonicity in `η` and `w` under frozen feasibility sets and
  non-monotonicity witnesses under recomputed feasibility (`prop:eta-w`).
* `transitRunningRisk_edge_bound`, `transitRunningRisk_total_bound`: single-edge and total
  max-rate transit risk and scalarized cost bounds (`lem:transit`).

## Source correspondence

* `main.tex`: Section 6 (`prop:frontier`, `thm:frontier-duality`,
  `eq:scalar-cap-conjugacy`, `lem:inert`, `prop:eta-w`, `lem:transit`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

private lemma ambientPressure_eq {G : Type*} (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inspiredInert_eq {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma narFrac_eq {G : Type*} (m : DecompressionModel G) (g : G) :
    m.narFrac g = m.fN2 g + m.eta * m.fO2 g := rfl
private lemma isFeasibleGas_iff_eq {G : Type*} (m : DecompressionModel G) (z : ℝ) (g : G) :
    m.IsFeasibleGas z g ↔
      m.pMin ≤ m.fO2 g * (m.pSurf + m.gamma * z - m.w) ∧
      m.fO2 g * (m.pSurf + m.gamma * z - m.w) ≤ m.pMax ∧
      ((m.fN2 g + m.eta * m.fO2 g) / (79 / 100 : ℝ) *
        (m.pSurf + m.gamma * z - m.w) + m.w - m.pSurf) / m.gamma ≤ m.endMax := Iff.rfl
private lemma menuChoiceA_eq : menuChoiceA = (![1, 6] : Fin 2 → ℝ) := rfl
private lemma menuChoiceB_eq : menuChoiceB = (![4, 4] : Fin 2 → ℝ) := rfl
private lemma menuChoiceC_eq : menuChoiceC = (![6, 1] : Fin 2 → ℝ) := rfl
private lemma nonconvexMenu_eq : nonconvexMenu = {menuChoiceA, menuChoiceB, menuChoiceC} := rfl

/-! ## Basic Shape of the Attainable Frontier (`prop:frontier`) -/

section FrontierShape

/-- Attainable relaxed time-risk outcome set `ℱ_H^{rel}` (`prop:frontier`). -/
def feasibleOutcomeSet {G : Type*} [Fintype G] (m : DecompressionModel G) (H : ℝ) :
    Set (ℝ × ℝ) :=
  {x | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ (p.horizon, p.totalRisk) = x}

/-- Definitional formula for `feasibleOutcomeSet`. -/
theorem feasibleOutcomeSet_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H : ℝ) :
    feasibleOutcomeSet m H =
      {x | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ (p.horizon, p.totalRisk) = x} := by
  unfold feasibleOutcomeSet; rfl

/-- Membership characterization for `feasibleOutcomeSet`. -/
@[simp, grind =]
theorem mem_feasibleOutcomeSet_iff {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    {x : ℝ × ℝ} : x ∈ feasibleOutcomeSet m H ↔
      ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ (p.horizon, p.totalRisk) = x := by
  unfold feasibleOutcomeSet; rfl

/-- Canonical embedding of a time-risk outcome pair `(T, R)` into `Fin 2 → ℝ`. -/
def outcomePairToVec (x : ℝ × ℝ) : Fin 2 → ℝ := ![x.1, x.2]

/-- Definitional formula for `outcomePairToVec`. -/
theorem outcomePairToVec_def (x : ℝ × ℝ) : outcomePairToVec x = ![x.1, x.2] := by
  unfold outcomePairToVec; rfl

/-- First coordinate of `outcomePairToVec x` equals time `x.1`. -/
@[simp, grind =] theorem outcomePairToVec_zero (x : ℝ × ℝ) : outcomePairToVec x 0 = x.1 := by
  unfold outcomePairToVec; rfl

/-- Second coordinate of `outcomePairToVec x` equals risk `x.2`. -/
@[simp, grind =] theorem outcomePairToVec_one (x : ℝ × ℝ) : outcomePairToVec x 1 = x.2 := by
  unfold outcomePairToVec; rfl

/-- Vector-valued representation of `feasibleOutcomeSet m H` in `Fin 2 → ℝ`. -/
def feasibleOutcomeVecSet {G : Type*} [Fintype G] (m : DecompressionModel G) (H : ℝ) :
    Set (Fin 2 → ℝ) :=
  outcomePairToVec '' feasibleOutcomeSet m H

/-- Definitional formula for `feasibleOutcomeVecSet`. -/
theorem feasibleOutcomeVecSet_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H : ℝ) :
    feasibleOutcomeVecSet m H = outcomePairToVec '' feasibleOutcomeSet m H := by
  unfold feasibleOutcomeVecSet; rfl

/-- Membership characterization for `feasibleOutcomeVecSet`. -/
@[simp, grind =]
theorem mem_feasibleOutcomeVecSet_iff {G : Type*} [Fintype G] {m : DecompressionModel G}
    {H : ℝ} {v : Fin 2 → ℝ} :
    v ∈ feasibleOutcomeVecSet m H ↔ ∃ x ∈ feasibleOutcomeSet m H, outcomePairToVec x = v := by
  unfold feasibleOutcomeVecSet; rfl

private noncomputable def noHoldRelaxed {G : Type*} [Fintype G] (m : DecompressionModel G) :
    RelaxedProfile m :=
  let _ : MeasurableSpace G := ⊤
  let _ : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let _ : DecidableEq G := Classical.decEq G
  (noHoldProfile m).toRelaxed

private lemma noHoldRelaxed_horizon {G : Type*} [Fintype G] (m : DecompressionModel G) :
    (noHoldRelaxed m).horizon = m.zStart / m.zDotMax := rfl

/-- `feasibleOutcomeSet m H` is nonempty if and only if `m.zStart / m.zDotMax ≤ H`. -/
theorem nonempty_feasibleOutcomeSet_iff {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H : ℝ) : (feasibleOutcomeSet m H).Nonempty ↔ m.zStart / m.zDotMax ≤ H :=
  ⟨fun ⟨_, hx⟩ => let ⟨p, hpH, _⟩ := mem_feasibleOutcomeSet_iff.mp hx
    (p.toDepthTrajectory.horizon_ge_transit m.hzDotMax.le).trans hpH,
   fun hH => ⟨((noHoldRelaxed m).horizon, (noHoldRelaxed m).totalRisk),
    mem_feasibleOutcomeSet_iff.mpr
      ⟨noHoldRelaxed m, (noHoldRelaxed_horizon m).symm ▸ hH, rfl⟩⟩⟩

/-- Compactness of the horizon-bounded relaxed outcome set `ℱ_H^{rel}` (`prop:frontier`). -/
theorem isCompact_feasibleOutcomeSet {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H : ℝ) : IsCompact (feasibleOutcomeSet m H) := by
  by_cases hH : m.zStart / m.zDotMax ≤ H
  · rcases m.hzStart.1.eq_or_lt with hz0 | hzS
    · have hzR : ∀ p : RelaxedProfile m, p.horizon = 0 ∧ p.totalRisk = m.psi m.pInit := fun p =>
        let h0 : p.horizon = 0 := p.toDepthTrajectory.horizon_eq_zero_iff.mpr hz0.symm
        ⟨h0, by rw [relaxed_totalRisk_eq, h0, intervalIntegral.integral_same, zero_add]
                simp [relaxed_tissueState_eq]⟩
      have hsing : feasibleOutcomeSet m H = {(0, m.psi m.pInit)} := by
        ext x; rw [mem_feasibleOutcomeSet_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨p, _, hx⟩ => hx ▸ Prod.ext (hzR p).1 (hzR p).2, fun h => ?_⟩
        refine ⟨noHoldRelaxed m, ?_, h.symm ▸ Prod.ext (hzR _).1 (hzR _).2⟩
        simpa [noHoldRelaxed_horizon, ← hz0, zero_div] using hH
      exact hsing ▸ isCompact_singleton
    · refine isCompact_iff_isSeqCompact.mpr fun x hx => ?_
      choose p hpH hpx using fun k => mem_feasibleOutcomeSet_iff.mp (hx k)
      let _ : MeasurableSpace G := ⊤
      obtain ⟨φ, pStar, hφ, hT, hR⟩ := exists_subseq_limit_relaxedProfile hzS p hpH
      refine ⟨(pStar.horizon, pStar.totalRisk), mem_feasibleOutcomeSet_iff.mpr
        ⟨pStar, le_of_tendsto hT (Eventually.of_forall fun r => hpH (φ r)), rfl⟩,
        φ, hφ, (hT.prodMk_nhds hR).congr fun r => hpx (φ r)⟩
  · have hemp : feasibleOutcomeSet m H = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hH ((nonempty_feasibleOutcomeSet_iff m H).mp ⟨x, hx⟩)
    exact hemp ▸ isCompact_empty

/-- Compactness of the vector-valued outcome set `feasibleOutcomeVecSet m H`. -/
theorem isCompact_feasibleOutcomeVecSet {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H : ℝ) : IsCompact (feasibleOutcomeVecSet m H) := by
  have hcont : Continuous outcomePairToVec := continuous_pi fun i => by
    fin_cases i <;> [simpa using continuous_fst; simpa using continuous_snd]
  rw [feasibleOutcomeVecSet_def]
  exact (isCompact_feasibleOutcomeSet m H).image hcont

/-- Every Pareto-efficient point of `ℱ_H^{rel}` is attained by a pure profile using
`m.envelopeSelector` with finitely many gas switches (`prop:frontier`). -/
theorem frontier_attained_pure_finiteSwitches {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) {H : ℝ} {xStar : ℝ × ℝ}
    (heff : Multiobjective.IsEfficient (feasibleOutcomeSet m H) outcomePairToVec xStar) :
    ∃ pPure : PureProfile m,
      pPure.horizon ≤ H ∧ (pPure.horizon, pPure.totalRisk) = xStar ∧
      (∀ t ∈ Set.Icc 0 pPure.horizon, pPure.g t = m.envelopeSelector (pPure.z t)) ∧
      (∀ t ∈ Set.Icc 0 pPure.horizon, m.IsMinInertGas (pPure.z t) (pPure.g t)) ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
        Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = pPure.horizon ∧
        ∀ k : Fin M, ∃ g : G, ∀ s ∈ Set.Ioo (t k.castSucc) (t k.succ), pPure.g s = g := by
  classical
  obtain ⟨p, hpH, hpx⟩ := mem_feasibleOutcomeSet_iff.mp heff.mem; subst hpx
  obtain ⟨pPure, hpath, hsel, hmin, hrisk, _, M, t, ht_mono, ht0, htM, hconst⟩ :=
    toEnvelope_of_relaxed p
  have hhor : pPure.horizon = p.horizon := congrArg DepthTrajectory.horizon hpath
  have hpure_mem : (pPure.horizon, pPure.totalRisk) ∈ feasibleOutcomeSet m H :=
    mem_feasibleOutcomeSet_iff.mpr
      ⟨pPure.toRelaxed, hhor ▸ hpH, Prod.ext pPure.toRelaxed_horizon pPure.toRelaxed_totalRisk⟩
  have heq := (Multiobjective.isEfficient_iff_eq_of_le.mp heff).2 _ hpure_mem fun i => by
    fin_cases i <;> [exact le_of_eq (by simp [hhor]); exact by simpa using hrisk]
  exact ⟨pPure, hhor ▸ hpH, Prod.ext (by simpa using congrFun heq 0)
    (by simpa using congrFun heq 1), hsel, hmin, M, t, ht_mono, ht0, htM, hconst⟩

/-- Pareto antitonicity of the efficient frontier (`prop:frontier`). -/
theorem frontier_antitone {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    {xStar : ℝ × ℝ}
    (heff : Multiobjective.IsEfficient (feasibleOutcomeSet m H) outcomePairToVec xStar) :
    (∀ x ∈ feasibleOutcomeSet m H, ¬ (x.1 < xStar.1 ∧ x.2 < xStar.2)) ∧
    (∀ x ∈ feasibleOutcomeSet m H,
      ¬ (x.1 ≤ xStar.1 ∧ x.2 ≤ xStar.2 ∧ (x.1 < xStar.1 ∨ x.2 < xStar.2))) ∧
    (∀ x ∈ feasibleOutcomeSet m H,
      Multiobjective.IsEfficient (feasibleOutcomeSet m H) outcomePairToVec x →
      x.1 < xStar.1 → xStar.2 < x.2) := by
  refine ⟨fun x hx hlt => heff.isWeaklyEfficient.not_stronglyDominates hx
    (Multiobjective.stronglyDominates_fin_two.mpr (by simpa using hlt)), fun x hx hle => ?_,
    fun x hx _ hlt => ?_⟩
  · refine heff.not_lt hx (Pi.lt_def.mpr ⟨fun i => by fin_cases i <;> simp [hle.1, hle.2.1], ?_⟩)
    rcases hle.2.2 with h1 | h2 <;> [exact ⟨0, by simpa using h1⟩; exact ⟨1, by simpa using h2⟩]
  · by_contra hle; push Not at hle
    exact heff.not_lt hx (Pi.lt_def.mpr
      ⟨fun i => by fin_cases i <;> [simpa using hlt.le; simpa using hle], 0, by simpa using hlt⟩)

/-- Finite-menu nonconvexity witness (`prop:frontier`, `ex:nonconvex-menu`): `nonconvexMenu` is
nonconvex, and `menuChoiceB` is Pareto efficient and risk-cap optimal at cap `4` yet minimizes
no nonnegative scalarization `v 0 + λ v 1` (`0 ≤ λ`). -/
theorem finiteMenu_frontier_nonconvex_witness :
    ¬ Convex ℝ nonconvexMenu ∧
    Multiobjective.IsEfficient nonconvexMenu id menuChoiceB ∧
    (menuChoiceB ∈ {v ∈ nonconvexMenu | v 1 ≤ 4} ∧
      IsMinOn (fun v : Fin 2 → ℝ => v 0) {v ∈ nonconvexMenu | v 1 ≤ 4} menuChoiceB) ∧
    (∀ {lam : ℝ}, 0 ≤ lam →
      ¬ IsMinOn (fun v : Fin 2 → ℝ => v 0 + lam * v 1) nonconvexMenu menuChoiceB) := by
  refine ⟨fun hconv => ?_, isEfficient_menuChoiceB, isMinOn_menuChoiceB_riskCap, fun hlam => ?_⟩
  · have hmem : (1 / 2 : ℝ) • menuChoiceA + (1 / 2 : ℝ) • menuChoiceC ∈ nonconvexMenu :=
      hconv (by rw [nonconvexMenu_eq]; simp) (by rw [nonconvexMenu_eq]; simp)
        (by norm_num) (by norm_num) (by norm_num)
    rw [nonconvexMenu_eq] at hmem
    rcases hmem with h | h | h <;> have h0 := congrFun h 0 <;>
      norm_num [menuChoiceA_eq, menuChoiceB_eq, menuChoiceC_eq] at h0
  · rcases hlam.eq_or_lt with rfl | hpos
    · intro hmin; have hA := @hmin menuChoiceA (by rw [nonconvexMenu_eq]; simp)
      norm_num [menuChoiceA_eq, menuChoiceB_eq] at hA
    · exact not_isMinOn_menuChoiceB_scalar hpos

end FrontierShape

/-! ## Frontier Duality and Exact Recovery (`thm:frontier-duality`, `eq:scalar-cap-conjugacy`) -/

section FrontierDuality

/-- Feasible risk-cap domain `{ρ : ℝ | ∃ π, T(π) ≤ H ∧ R(π) ≤ ρ}`. -/
def cappedFeasibleDomain {G : Type*} [Fintype G] (m : DecompressionModel G) (H : ℝ) : Set ℝ :=
  {rho : ℝ | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ p.totalRisk ≤ rho}

/-- Definitional formula for `cappedFeasibleDomain`. -/
theorem cappedFeasibleDomain_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H : ℝ) :
    cappedFeasibleDomain m H =
      {rho : ℝ | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ p.totalRisk ≤ rho} := by
  unfold cappedFeasibleDomain; rfl

/-- Membership characterization for `cappedFeasibleDomain`. -/
@[simp, grind =]
theorem mem_cappedFeasibleDomain_iff {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    {rho : ℝ} :
    rho ∈ cappedFeasibleDomain m H ↔ ∃ x ∈ feasibleOutcomeSet m H, x.2 ≤ rho := by
  unfold cappedFeasibleDomain
  exact ⟨fun ⟨p, hpH, hpR⟩ => ⟨(p.horizon, p.totalRisk),
    mem_feasibleOutcomeSet_iff.mpr ⟨p, hpH, rfl⟩, hpR⟩, fun ⟨_, hx, hpR⟩ => by
    obtain ⟨p, hpH, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hx; exact ⟨p, hpH, hpR⟩⟩

/-- Real-valued capped frontier `inf {T(π) : T(π) ≤ H, R(π) ≤ ρ}`. -/
noncomputable def frontierCappedReal {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H rho : ℝ) : ℝ :=
  sInf {T : ℝ | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ p.totalRisk ≤ rho ∧ p.horizon = T}

/-- Definitional formula for `frontierCappedReal`. -/
theorem frontierCappedReal_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H rho : ℝ) :
    frontierCappedReal m H rho =
      sInf {T : ℝ | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ p.totalRisk ≤ rho ∧ p.horizon = T} := by
  unfold frontierCappedReal; rfl

/-- Extended capped frontier `C_H(ρ) : WithTop ℝ`, equal to `⊤` when `ρ` is infeasible
(`thm:frontier-duality`). -/
noncomputable def frontierCappedValue {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H rho : ℝ) : WithTop ℝ := by
  classical
  exact if rho ∈ cappedFeasibleDomain m H then (frontierCappedReal m H rho : WithTop ℝ) else ⊤

/-- Definitional formula for `frontierCappedValue`. -/
theorem frontierCappedValue_def {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H rho : ℝ) :
    frontierCappedValue m H rho =
      @ite (WithTop ℝ) (rho ∈ cappedFeasibleDomain m H) (Classical.propDecidable _)
        (frontierCappedReal m H rho : WithTop ℝ) ⊤ := by
  unfold frontierCappedValue; rfl

/-- `frontierCappedValue m H rho = ⊤` if and only if `rho ∉ cappedFeasibleDomain m H`. -/
@[simp, grind =]
theorem frontierCappedValue_eq_top_iff {G : Type*} [Fintype G] {m : DecompressionModel G}
    {H rho : ℝ} : frontierCappedValue m H rho = ⊤ ↔ rho ∉ cappedFeasibleDomain m H := by
  classical rw [frontierCappedValue_def]; split_ifs with h <;> simp [h, WithTop.coe_ne_top]

/-- Exact finite-cap formula for `frontierCappedValue` on feasible caps. -/
theorem frontierCappedValue_eq_coe {G : Type*} [Fintype G] {m : DecompressionModel G}
    {H rho : ℝ} (hrho : rho ∈ cappedFeasibleDomain m H) :
    frontierCappedValue m H rho = (frontierCappedReal m H rho : WithTop ℝ) := by
  classical rw [frontierCappedValue_def]; exact ite_eq_left_iff.mpr fun h => absurd hrho h

/-- Scalarized optimal frontier `J_H(λ) = inf_{(T, R) ∈ ℱ_H^{rel}} (T + λ R)`
(`thm:frontier-duality`). -/
noncomputable def frontierScalarValue {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H lam : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ p.scalarCost lam = v}

/-- Definitional formula for `frontierScalarValue`. -/
theorem frontierScalarValue_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H lam : ℝ) :
    frontierScalarValue m H lam =
      sInf {v : ℝ | ∃ p : RelaxedProfile m, p.horizon ≤ H ∧ p.scalarCost lam = v} := by
  unfold frontierScalarValue; rfl

/-- Lagrangian dual frontier `D_H(ρ) = sup_{λ ≥ 0} (J_H(λ) - λ ρ)` (`thm:frontier-duality`). -/
noncomputable def frontierDualValue {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H rho : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ frontierScalarValue m H lam - lam * rho = v}

/-- Definitional formula for `frontierDualValue`. -/
theorem frontierDualValue_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H rho : ℝ) :
    frontierDualValue m H rho =
      sSup {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ frontierScalarValue m H lam - lam * rho = v} := by
  unfold frontierDualValue; rfl

/-- Extended-real capped frontier `C_H(ρ) : EReal`. -/
noncomputable def frontierCappedEReal {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H rho : ℝ) : EReal := by
  classical
  exact if rho ∈ cappedFeasibleDomain m H then (frontierCappedReal m H rho : EReal) else ⊤

/-- Definitional formula for `frontierCappedEReal`. -/
theorem frontierCappedEReal_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H rho : ℝ) :
    frontierCappedEReal m H rho =
      @ite EReal (rho ∈ cappedFeasibleDomain m H) (Classical.propDecidable _)
        (frontierCappedReal m H rho : EReal) ⊤ := by
  unfold frontierCappedEReal; rfl

/-- Extended-real Lagrangian dual frontier `D_H(ρ) = ⨆_{λ ≥ 0} (J_H(λ) - λ ρ) : EReal`. -/
noncomputable def frontierDualEReal {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H rho : ℝ) : EReal :=
  ⨆ (lam : ℝ) (_ : 0 ≤ lam), ((frontierScalarValue m H lam - lam * rho : ℝ) : EReal)

/-- Definitional formula for `frontierDualEReal`. -/
theorem frontierDualEReal_def {G : Type*} [Fintype G] (m : DecompressionModel G) (H rho : ℝ) :
    frontierDualEReal m H rho =
      ⨆ (lam : ℝ) (_ : 0 ≤ lam), ((frontierScalarValue m H lam - lam * rho : ℝ) : EReal) := by
  unfold frontierDualEReal; rfl

private lemma frontierCappedReal_eq_sInf_outcome {G : Type*} [Fintype G]
    (m : DecompressionModel G) (H rho : ℝ) :
    frontierCappedReal m H rho =
      sInf {T : ℝ | ∃ x ∈ feasibleOutcomeSet m H, x.2 ≤ rho ∧ x.1 = T} := by
  rw [frontierCappedReal_def]; congr 1; ext T
  refine ⟨fun ⟨p, hpH, hpR, hT⟩ => ⟨_, mem_feasibleOutcomeSet_iff.mpr ⟨p, hpH, rfl⟩, hpR, hT⟩,
    fun ⟨_, hx, hpR, hT⟩ => ?_⟩
  obtain ⟨p, hpH, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hx; exact ⟨p, hpH, hpR, hT⟩

private lemma frontierScalarValue_eq_sInf_outcome {G : Type*} [Fintype G]
    (m : DecompressionModel G) (H lam : ℝ) :
    frontierScalarValue m H lam =
      sInf {v : ℝ | ∃ x ∈ feasibleOutcomeSet m H, x.1 + lam * x.2 = v} := by
  rw [frontierScalarValue_def]; congr 1; ext v
  refine ⟨fun ⟨p, hpH, hpv⟩ => ⟨_, mem_feasibleOutcomeSet_iff.mpr ⟨p, hpH, rfl⟩,
      by simpa [relaxed_scalarCost_eq] using hpv⟩, fun ⟨_, hx, hpv⟩ => ?_⟩
  obtain ⟨p, hpH, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hx
  exact ⟨p, hpH, by simpa [relaxed_scalarCost_eq] using hpv⟩

/-- Existence of a minimum-risk attainable outcome on `ℱ_H^{rel}`. -/
theorem exists_minRisk_outcome {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) :
    ∃ xMin ∈ feasibleOutcomeSet m H, ∀ x ∈ feasibleOutcomeSet m H, xMin.2 ≤ x.2 :=
  (isCompact_feasibleOutcomeSet m H).exists_isMinOn hH continuous_snd.continuousOn

/-- Whenever `ℱ_H^{rel}` is nonempty, `cappedFeasibleDomain m H` is a closed half-line `[R_min, ∞)`
with `0 ≤ R_min`. -/
theorem cappedFeasibleDomain_eq_Ici {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) :
    ∃ Rmin : ℝ, 0 ≤ Rmin ∧ cappedFeasibleDomain m H = Set.Ici Rmin := by
  obtain ⟨xMin, hxMin, hmin⟩ := exists_minRisk_outcome hH
  obtain ⟨pMin, hpMinH, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hxMin
  refine ⟨pMin.totalRisk, pMin.totalRisk_nonneg, ?_⟩
  ext rho; rw [mem_cappedFeasibleDomain_iff, Set.mem_Ici]
  exact ⟨fun ⟨x, hx, hxr⟩ => (hmin x hx).trans hxr,
    fun h => ⟨_, mem_feasibleOutcomeSet_iff.mpr ⟨pMin, hpMinH, rfl⟩, h⟩⟩

/-- Every feasible risk cap `ρ ∈ cappedFeasibleDomain m H` admits an attaining capped optimum. -/
theorem exists_capped_optimum_outcome {G : Type*} [Fintype G] {m : DecompressionModel G}
    {H rho : ℝ} (hrho : rho ∈ cappedFeasibleDomain m H) :
    ∃ xStar ∈ feasibleOutcomeSet m H,
      xStar.2 ≤ rho ∧ xStar.1 = frontierCappedReal m H rho ∧
      ∀ x ∈ feasibleOutcomeSet m H, x.2 ≤ rho → xStar.1 ≤ x.1 := by
  obtain ⟨x₀, hx₀, hx₀R⟩ := mem_cappedFeasibleDomain_iff.mp hrho
  obtain ⟨xStar, ⟨hxStar, hxStarR⟩, hmin⟩ :=
    ((isCompact_feasibleOutcomeSet m H).inter_right
      (isClosed_le continuous_snd continuous_const)).exists_isMinOn
      ⟨x₀, hx₀, hx₀R⟩ continuous_fst.continuousOn
  have heq : xStar.1 = frontierCappedReal m H rho := by
    rw [frontierCappedReal_eq_sInf_outcome]
    exact le_antisymm (le_csInf ⟨xStar.1, xStar, hxStar, hxStarR, rfl⟩
      fun _ ⟨_, hx, hxr, hxT⟩ => hxT ▸ hmin ⟨hx, hxr⟩)
      (csInf_le ⟨xStar.1, fun _ ⟨_, hx, hxr, hxT⟩ => hxT ▸ hmin ⟨hx, hxr⟩⟩
        ⟨xStar, hxStar, hxStarR, rfl⟩)
  exact ⟨xStar, hxStar, hxStarR, heq, fun _ hx hxr => hmin ⟨hx, hxr⟩⟩

/-- When `ℱ_H^{rel}` is nonempty, `J_H(λ)` is attained on `ℱ_H^{rel}` for every `λ : ℝ`. -/
theorem exists_scalar_optimum_outcome {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) (lam : ℝ) :
    ∃ xStar ∈ feasibleOutcomeSet m H,
      xStar.1 + lam * xStar.2 = frontierScalarValue m H lam ∧
      ∀ x ∈ feasibleOutcomeSet m H, frontierScalarValue m H lam ≤ x.1 + lam * x.2 := by
  obtain ⟨xStar, hxStar, hmin⟩ := (isCompact_feasibleOutcomeSet m H).exists_isMinOn hH
    (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
  have heq : xStar.1 + lam * xStar.2 = frontierScalarValue m H lam := by
    rw [frontierScalarValue_eq_sInf_outcome]
    exact le_antisymm (le_csInf ⟨_, xStar, hxStar, rfl⟩ fun _ ⟨_, hx, hxv⟩ => hxv ▸ hmin hx)
      (csInf_le ⟨xStar.1 + lam * xStar.2, fun _ ⟨_, hx, hxv⟩ => hxv ▸ hmin hx⟩
        ⟨xStar, hxStar, rfl⟩)
  exact ⟨xStar, hxStar, heq, fun x hx => heq ▸ hmin hx⟩

private lemma bddAbove_dualSet {G : Type*} [Fintype G] {m : DecompressionModel G} {H rho : ℝ}
    (hrho : rho ∈ cappedFeasibleDomain m H) :
    BddAbove {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ frontierScalarValue m H lam - lam * rho = v} := by
  obtain ⟨x, hx, hxr⟩ := mem_cappedFeasibleDomain_iff.mp hrho
  refine ⟨x.1, ?_⟩; rintro _ ⟨lam, hlam, rfl⟩
  obtain ⟨_, _, _, hle⟩ := exists_scalar_optimum_outcome ⟨x, hx⟩ lam
  linarith [hle x hx, mul_le_mul_of_nonneg_left hxr hlam]

private lemma frontierDualEReal_eq_coe_frontierDualValue {G : Type*} [Fintype G]
    {m : DecompressionModel G} {H rho : ℝ} (hrho : rho ∈ cappedFeasibleDomain m H) :
    frontierDualEReal m H rho = (frontierDualValue m H rho : EReal) := by
  rw [frontierDualEReal_def, frontierDualValue_def]
  set S : Set ℝ := {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ frontierScalarValue m H lam - lam * rho = v}
  have hSbdd : BddAbove S := bddAbove_dualSet hrho
  refine le_antisymm (iSup₂_le fun lam hlam =>
      EReal.coe_le_coe_iff.mpr (le_csSup hSbdd ⟨lam, hlam, rfl⟩))
    (EReal.ge_of_forall_gt_iff_ge.mp fun t ht => ?_)
  obtain ⟨_, ⟨lam, hlam, rfl⟩, htv⟩ :=
    (lt_csSup_iff hSbdd ⟨_, 0, le_rfl, rfl⟩).mp (EReal.coe_lt_coe_iff.mp ht)
  exact (EReal.coe_lt_coe_iff.mpr htv).le.trans
    (le_iSup₂ (f := fun l (_ : 0 ≤ l) =>
      ((frontierScalarValue m H l - l * rho : ℝ) : EReal)) lam hlam)

private lemma frontierDualEReal_eq_top_of_notMem {G : Type*} [Fintype G]
    {m : DecompressionModel G} {H rho : ℝ} (hH : (feasibleOutcomeSet m H).Nonempty)
    (hrho : rho ∉ cappedFeasibleDomain m H) : frontierDualEReal m H rho = ⊤ := by
  obtain ⟨Rmin, _, hdom_eq⟩ := cappedFeasibleDomain_eq_Ici hH
  rw [hdom_eq, Set.mem_Ici] at hrho
  have hdiff : 0 < Rmin - rho := sub_pos.mpr (not_le.mp hrho)
  rw [EReal.eq_top_iff_forall_lt]; intro t
  set lam : ℝ := max 0 ((t + 1) / (Rmin - rho))
  have hlam : 0 ≤ lam := le_max_left _ _
  obtain ⟨xStar, hxStar, hJ_eq, _⟩ := exists_scalar_optimum_outcome hH lam
  obtain ⟨pStar, _, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hxStar
  have hRmin_le : Rmin ≤ pStar.totalRisk :=
    (hdom_eq ▸ mem_cappedFeasibleDomain_iff.mpr ⟨_, hxStar, le_rfl⟩ : pStar.totalRisk ∈ Set.Ici _)
  have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 ((t + 1) / (Rmin - rho))) hdiff.le
  rw [div_mul_cancel₀ _ hdiff.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hRmin_le rho) hlam
  have ht_lt : t < frontierScalarValue m H lam - lam * rho := by linarith [pStar.hhorizon]
  exact (EReal.coe_lt_coe_iff.mpr ht_lt).trans_le (frontierDualEReal_def m H rho ▸
    le_iSup₂ (f := fun l (_ : 0 ≤ l) =>
      ((frontierScalarValue m H l - l * rho : ℝ) : EReal)) lam hlam)

/-- Conjugacy between the scalarized value `J_H(λ)` and the capped frontier `C_H(ρ)`
(`eq:scalar-cap-conjugacy`). -/
theorem frontier_scalar_cap_conjugacy {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) :
    frontierScalarValue m H lam =
      sInf {v : ℝ | ∃ rho ∈ cappedFeasibleDomain m H,
        0 ≤ rho ∧ frontierCappedReal m H rho + lam * rho = v} ∧
    (frontierScalarValue m H lam : EReal) =
      ⨅ (rho : ℝ) (_ : 0 ≤ rho), frontierCappedEReal m H rho + ((lam * rho : ℝ) : EReal) := by
  obtain ⟨xStar, hxStar, hJ_eq, _⟩ := exists_scalar_optimum_outcome hH lam
  obtain ⟨pStar, _, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hxStar
  have hR_dom : pStar.totalRisk ∈ cappedFeasibleDomain m H :=
    mem_cappedFeasibleDomain_iff.mpr ⟨_, hxStar, le_rfl⟩
  have hCR_le : frontierCappedReal m H pStar.totalRisk ≤ pStar.horizon :=
    let ⟨_, _, _, hxC_eq, hxC_min⟩ := exists_capped_optimum_outcome hR_dom
    hxC_eq ▸ hxC_min _ hxStar le_rfl
  have h_le : ∀ rho ∈ cappedFeasibleDomain m H,
      frontierScalarValue m H lam ≤ frontierCappedReal m H rho + lam * rho := fun rho hrho => by
    obtain ⟨xC, hxC, hxCR, hxC_eq, _⟩ := exists_capped_optimum_outcome hrho
    obtain ⟨_, _, _, hJ_min⟩ := exists_scalar_optimum_outcome hH lam
    linarith [hJ_min xC hxC, mul_le_mul_of_nonneg_left hxCR hlam]
  set S : Set ℝ :=
    {v : ℝ | ∃ rho ∈ cappedFeasibleDomain m H, 0 ≤ rho ∧ frontierCappedReal m H rho + lam * rho = v}
  have hcs : sInf S ≤ frontierCappedReal m H pStar.totalRisk + lam * pStar.totalRisk :=
    csInf_le ⟨frontierScalarValue m H lam, fun _ ⟨rho, hrho, _, h⟩ => h ▸ h_le rho hrho⟩
      ⟨pStar.totalRisk, hR_dom, pStar.totalRisk_nonneg, rfl⟩
  refine ⟨le_antisymm (le_csInf ⟨_, pStar.totalRisk, hR_dom, pStar.totalRisk_nonneg, rfl⟩
        fun _ ⟨rho, hrho, _, h⟩ => h ▸ h_le rho hrho) (hcs.trans (by linarith)),
    le_antisymm (le_iInf₂ fun rho _ => ?_)
      ((iInf₂_le pStar.totalRisk pStar.totalRisk_nonneg).trans ?_)⟩
  · classical rw [frontierCappedEReal_def]; split_ifs with hrho
    · rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr (h_le rho hrho)
    · rw [EReal.top_add_coe]; exact le_top
  · classical
    rw [frontierCappedEReal_def, ite_eq_left_iff.mpr fun h => absurd hR_dom h, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma frontierDualValue_le_frontierCappedReal {G : Type*} [Fintype G]
    {m : DecompressionModel G} {H rho : ℝ} (hH : (feasibleOutcomeSet m H).Nonempty)
    (hrho : rho ∈ cappedFeasibleDomain m H) :
    frontierDualValue m H rho ≤ frontierCappedReal m H rho := by
  obtain ⟨xC, hxC, hxCR, hxC_eq, _⟩ := exists_capped_optimum_outcome hrho
  obtain ⟨pC, _, rfl⟩ := mem_feasibleOutcomeSet_iff.mp hxC
  rw [frontierDualValue_def]; refine Real.sSup_le ?_ (hxC_eq ▸ pC.hhorizon)
  rintro _ ⟨lam, hlam, rfl⟩; obtain ⟨_, _, _, hle⟩ := exists_scalar_optimum_outcome hH lam
  linarith [hle _ hxC, mul_le_mul_of_nonneg_left hxCR hlam]

/-- Weak duality (`thm:frontier-duality` (a)): `D_H(ρ) ≤ C_H(ρ)` for every `ρ`. -/
theorem frontierDual_le_capped {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) (rho : ℝ) :
    (frontierDualValue m H rho : WithTop ℝ) ≤ frontierCappedValue m H rho ∧
    frontierDualEReal m H rho ≤ frontierCappedEReal m H rho := by
  by_cases hrho : rho ∈ cappedFeasibleDomain m H
  · have hle := frontierDualValue_le_frontierCappedReal hH hrho
    refine ⟨by rw [frontierCappedValue_eq_coe hrho, WithTop.coe_le_coe]; exact hle, ?_⟩
    classical rw [frontierDualEReal_eq_coe_frontierDualValue hrho, frontierCappedEReal_def,
      ite_eq_left_iff.mpr fun h => absurd hrho h, EReal.coe_le_coe_iff]; exact hle
  · refine ⟨(frontierCappedValue_eq_top_iff.mpr hrho).symm ▸ le_top, ?_⟩
    classical rw [frontierCappedEReal_def, ite_eq_right_iff.mpr fun h => absurd h hrho]
    exact le_top

/-- Extended-real `D_H` is lower semicontinuous, convex, and nonincreasing (`thm:frontier-duality`
(b)). -/
theorem frontierDualEReal_lsc_convex_antitone {G : Type*} [Fintype G]
    (m : DecompressionModel G) (H : ℝ) :
    LowerSemicontinuous (frontierDualEReal m H) ∧
    Convex ℝ {p : ℝ × ℝ | frontierDualEReal m H p.1 ≤ (p.2 : EReal)} ∧
    Antitone (frontierDualEReal m H) := by
  refine ⟨?_, fun p hp q hq a b ha hb hab => ?_, fun x y hxy => ?_⟩
  · rw [show frontierDualEReal m H = fun rho =>
        ⨆ (lam : ℝ) (_ : 0 ≤ lam), ((frontierScalarValue m H lam - lam * rho : ℝ) : EReal) from
      funext (frontierDualEReal_def m H)]
    exact lowerSemicontinuous_biSup fun lam _ => (continuous_coe_real_ereal.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).lowerSemicontinuous
  · change frontierDualEReal m H (a * p.1 + b * q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [frontierDualEReal_def]; refine iSup₂_le fun lam hlam => ?_
    have hp_l := EReal.coe_le_coe_iff.mp ((le_iSup₂ (f := fun l (_ : 0 ≤ l) =>
      ((frontierScalarValue m H l - l * p.1 : ℝ) : EReal)) lam hlam).trans hp)
    have hq_l := EReal.coe_le_coe_iff.mp ((le_iSup₂ (f := fun l (_ : 0 ≤ l) =>
      ((frontierScalarValue m H l - l * q.1 : ℝ) : EReal)) lam hlam).trans hq)
    rw [EReal.coe_le_coe_iff]
    nlinarith [show (a + b) * frontierScalarValue m H lam = frontierScalarValue m H lam by
      rw [hab, one_mul]]
  · rw [frontierDualEReal_def, frontierDualEReal_def]
    refine iSup₂_le fun lam hlam => le_trans (EReal.coe_le_coe_iff.mpr (by nlinarith))
      (le_iSup₂ (f := fun l (_ : 0 ≤ l) =>
        ((frontierScalarValue m H l - l * x : ℝ) : EReal)) lam hlam)

/-- Maximality of `D_H` in `EReal`: every lower semicontinuous, convex, nonincreasing minorant of
`C_H` lies below `D_H` (`thm:frontier-duality` (b)). -/
theorem frontierDualEReal_greatest {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) {g : ℝ → EReal}
    (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_anti : Antitone g)
    (hg_le : ∀ rho, g rho ≤ frontierCappedEReal m H rho) :
    ∀ rho, g rho ≤ frontierDualEReal m H rho := by
  have hg_ntop : ∀ rho ∈ cappedFeasibleDomain m H, g rho ≠ ⊤ := fun rho hdom htop => by
    have hle := hg_le rho
    classical rw [frontierCappedEReal_def, ite_eq_left_iff.mpr fun h => absurd hdom h, htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  by_cases hbot_ex : ∃ x₁ : ℝ, g x₁ = ⊥
  · obtain ⟨x₁, hx₁⟩ := hbot_ex
    intro rho; by_cases hdom : rho ∈ cappedFeasibleDomain m H
    · suffices g rho = ⊥ by rw [this]; exact bot_le
      by_contra hne
      have hrhox : rho < x₁ := by_contra fun hle => (EReal.bot_lt_coe _).not_ge <| by
        have h1 := (hg_anti (not_lt.mp hle)).trans_eq hx₁
        rwa [← EReal.coe_toReal (hg_ntop rho hdom) hne] at h1
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hg_lsc.isOpen_preimage ⊥).mem_nhds
        (by rw [Set.mem_preimage, ← EReal.coe_toReal (hg_ntop rho hdom) hne]
            exact EReal.bot_lt_coe _))
      set t : ℝ := min (1 / 2) (δ / (2 * (x₁ - rho)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
      have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hz_ball : (1 - t) * rho + t * x₁ ∈ Metric.ball rho δ := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 - t) * rho + t * x₁ - rho = t * (x₁ - rho)
          by ring, abs_of_nonneg (mul_nonneg ht_pos.le (by linarith))]
        have h1 := mul_le_mul_of_nonneg_right
          (min_le_right (1 / 2) (δ / (2 * (x₁ - rho)))) (sub_nonneg.mpr hrhox.le)
        have h2 : δ / (2 * (x₁ - rho)) * (x₁ - rho) = δ / 2 := by
          field_simp [show x₁ - rho ≠ 0 by linarith]
        linarith
      have hbot : g ((1 - t) * rho + t * x₁) = ⊥ := (EReal.eq_bot_iff_forall_lt _).mpr fun N => by
        have hp : (rho, (g rho).toReal) ∈ {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} :=
          EReal.le_coe_toReal (hg_ntop rho hdom)
        have hq : (x₁, (N - 1 - (1 - t) * (g rho).toReal) / t) ∈
            {p : ℝ × ℝ | g p.1 ≤ (p.2 : EReal)} := by
          change g x₁ ≤ _; rw [hx₁]; exact bot_le
        have hcomb := hg_conv hp hq (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
        change g ((1 - t) * rho + t * x₁) ≤ _ at hcomb
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hcomb
        rw [show (1 - t) * (g rho).toReal + t * ((N - 1 - (1 - t) * (g rho).toReal) / t) =
          N - 1 by field_simp [ht_pos.ne']; ring] at hcomb
        exact hcomb.trans_lt (EReal.coe_lt_coe_iff.mpr (sub_one_lt N))
      exact absurd hbot (hball hz_ball).ne'
    · rw [frontierDualEReal_eq_top_of_notMem hH hdom]; exact le_top
  · push Not at hbot_ex
    intro rho₀; refine EReal.ge_of_forall_gt_iff_ge.mp fun t ht => ?_
    obtain ⟨x₀, hx₀, _, _, _⟩ := exists_capped_optimum_outcome
      (mem_cappedFeasibleDomain_iff.mpr ⟨hH.some, hH.some_mem, le_rfl⟩)
    have hdom₀ : x₀.2 ∈ cappedFeasibleDomain m H :=
      mem_cappedFeasibleDomain_iff.mpr ⟨_, hx₀, le_rfl⟩
    obtain ⟨ℓ, c, haff, hval⟩ := TauCeti.exists_affine_le_of_lt hg_conv hg_lsc hbot_ex ht
    have hℓ_eq : ∀ x : ℝ, ℓ x + c = c + ℓ 1 * x := fun x => by
      have hx : ℓ x = x * ℓ 1 := by simpa [smul_eq_mul] using map_smul ℓ x (1 : ℝ)
      rw [hx]; ring
    have hslope : ℓ 1 ≤ 0 := by_contra fun hpos => by
      push Not at hpos
      set M : ℝ := max x₀.2 (((g x₀.2).toReal - c + 1) / ℓ 1)
      have hgM : g M ≤ ((g x₀.2).toReal : EReal) :=
        (hg_anti (le_max_left _ _)).trans (EReal.le_coe_toReal (hg_ntop x₀.2 hdom₀))
      have hmul := mul_le_mul_of_nonneg_right
        (le_max_right x₀.2 (((g x₀.2).toReal - c + 1) / ℓ 1)) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      have h1 := EReal.coe_le_coe_iff.mp ((haff M).trans hgM)
      rw [hℓ_eq] at h1; linarith
    set lam : ℝ := -ℓ 1; have hlam : 0 ≤ lam := neg_nonneg.mpr hslope
    have hc_le : c ≤ frontierScalarValue m H lam := by
      obtain ⟨yStar, hyStar, hyJ, _⟩ := exists_scalar_optimum_outcome hH lam
      have hy_dom : yStar.2 ∈ cappedFeasibleDomain m H :=
        mem_cappedFeasibleDomain_iff.mpr ⟨_, hyStar, le_rfl⟩
      have hyC : frontierCappedReal m H yStar.2 ≤ yStar.1 :=
        let ⟨_, _, _, hEq, hmin⟩ := exists_capped_optimum_outcome hy_dom
        hEq ▸ hmin yStar hyStar le_rfl
      have hgy : ((c - lam * yStar.2 : ℝ) : EReal) ≤ (yStar.1 : EReal) := by
        refine le_trans ?_ (EReal.coe_le_coe_iff.mpr hyC)
        refine (le_trans ?_ (hg_le yStar.2)).trans_eq (by
          classical rw [frontierCappedEReal_def, ite_eq_left_iff.mpr fun h => absurd hy_dom h])
        rw [show c - lam * yStar.2 = ℓ yStar.2 + c by rw [hℓ_eq]; dsimp [lam]; ring]
        exact haff yStar.2
      rw [EReal.coe_le_coe_iff] at hgy; linarith
    have ht_le : t ≤ frontierScalarValue m H lam - lam * rho₀ := by
      rw [← hval, hℓ_eq]; dsimp only [lam]; linarith
    exact (EReal.coe_le_coe_iff.mpr ht_le).trans (frontierDualEReal_def m H rho₀ ▸
      le_iSup₂ (f := fun l (_ : 0 ≤ l) =>
        ((frontierScalarValue m H l - l * rho₀ : ℝ) : EReal)) lam hlam)

/-- Lower semicontinuity of `D_H` on `cappedFeasibleDomain m H` (`thm:frontier-duality` (b)). -/
theorem lowerSemicontinuousOn_frontierDualValue {G : Type*} [Fintype G]
    (m : DecompressionModel G) (H : ℝ) :
    LowerSemicontinuousOn (frontierDualValue m H) (cappedFeasibleDomain m H) := by
  refine lowerSemicontinuousOn_iff_preimage_Iic.mpr fun b =>
    ⟨frontierDualEReal m H ⁻¹' Set.Iic (b : EReal),
      (frontierDualEReal_lsc_convex_antitone m H).1.isClosed_preimage (b : EReal), ?_⟩
  ext rho; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
  exact and_congr_right fun hrho => by
    rw [frontierDualEReal_eq_coe_frontierDualValue hrho, EReal.coe_le_coe_iff]

/-- Convexity of `D_H` on `cappedFeasibleDomain m H` (`thm:frontier-duality` (b)). -/
theorem convexOn_frontierDualValue {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) :
    ConvexOn ℝ (cappedFeasibleDomain m H) (frontierDualValue m H) := by
  obtain ⟨Rmin, _, hdom_eq⟩ := cappedFeasibleDomain_eq_Ici hH
  refine ⟨hdom_eq ▸ convex_Ici Rmin, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]; rw [frontierDualValue_def]
  refine csSup_le ⟨frontierScalarValue m H 0 - 0 * (a * x + b * y), 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hx_le := frontierDualValue_def m H x ▸ le_csSup (bddAbove_dualSet hx) ⟨lam, hlam, rfl⟩
  have hy_le := frontierDualValue_def m H y ▸ le_csSup (bddAbove_dualSet hy) ⟨lam, hlam, rfl⟩
  nlinarith [show (a + b) * frontierScalarValue m H lam = frontierScalarValue m H lam by
    rw [hab, one_mul]]

/-- Nonincreasingness of `D_H` on `cappedFeasibleDomain m H` (`thm:frontier-duality` (b)). -/
theorem antitoneOn_frontierDualValue {G : Type*} [Fintype G] (m : DecompressionModel G)
    (H : ℝ) : AntitoneOn (frontierDualValue m H) (cappedFeasibleDomain m H) := by
  intro x hx y _ hxy; rw [frontierDualValue_def]
  refine csSup_le ⟨frontierScalarValue m H 0 - 0 * y, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hx_le := frontierDualValue_def m H x ▸ le_csSup (bddAbove_dualSet hx) ⟨lam, hlam, rfl⟩
  nlinarith

/-- Real-valued maximality of `D_H` (`thm:frontier-duality` (b)). -/
theorem frontierDualValue_greatest {G : Type*} [Fintype G] {m : DecompressionModel G} {H : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) {g : ℝ → ℝ}
    (hg_lsc : LowerSemicontinuousOn g (cappedFeasibleDomain m H))
    (hg_conv : ConvexOn ℝ (cappedFeasibleDomain m H) g)
    (hg_anti : AntitoneOn g (cappedFeasibleDomain m H))
    (hg_le : ∀ rho ∈ cappedFeasibleDomain m H,
      (g rho : WithTop ℝ) ≤ frontierCappedValue m H rho) :
    ∀ rho ∈ cappedFeasibleDomain m H, g rho ≤ frontierDualValue m H rho := by
  classical
  obtain ⟨Rmin, _, hdom_eq⟩ := cappedFeasibleDomain_eq_Ici hH
  let gExt : ℝ → EReal :=
    fun rho => if rho ∈ cappedFeasibleDomain m H then (g rho : EReal) else ⊤
  have hgExt_lsc : LowerSemicontinuous gExt :=
    lowerSemicontinuous_iff_isClosed_preimage.mpr fun c => by
      induction c using EReal.rec with
      | bot =>
        have hemp : gExt ⁻¹' Set.Iic ⊥ = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
          change (if x ∈ cappedFeasibleDomain m H then (g x : EReal) else ⊤) ≤ ⊥ at hx
          split_ifs at hx
          · exact (EReal.bot_lt_coe _).not_ge hx
          · exact top_ne_bot (le_bot_iff.mp hx)
        exact hemp ▸ isClosed_empty
      | top => exact (show gExt ⁻¹' Set.Iic ⊤ = Set.univ by ext x; simp) ▸ isClosed_univ
      | coe r =>
        obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hg_lsc r
        have heq : gExt ⁻¹' Set.Iic (r : EReal) = cappedFeasibleDomain m H ∩ g ⁻¹' Set.Iic r := by
          ext x; simp only [gExt, Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
          split_ifs with hx <;> simp [hx, EReal.coe_le_coe_iff]
        rw [heq, hv_eq]; exact (hdom_eq ▸ isClosed_Ici).inter hv_closed
  have hgExt_anti : Antitone gExt := fun x y hxy => by
    dsimp only [gExt]; split_ifs with hy hx hx
    · exact EReal.coe_le_coe_iff.mpr (hg_anti hx hy hxy)
    · exact le_top
    · exfalso; rw [hdom_eq, Set.mem_Ici] at hx hy; exact hy (hx.trans hxy)
    · exact le_top
  have hgExt_le : ∀ rho, gExt rho ≤ frontierCappedEReal m H rho := fun rho => by
    dsimp only [gExt]; rw [frontierCappedEReal_def]; split_ifs with hrho
    · have h1 := hg_le rho hrho
      rwa [frontierCappedValue_eq_coe hrho, WithTop.coe_le_coe, ← EReal.coe_le_coe_iff] at h1
    · exact le_top
  intro rho hrho
  have hmain := frontierDualEReal_greatest hH hgExt_lsc
    (TauCeti.convexOn_iff_convex_epigraph_ite.mp hg_conv) hgExt_anti hgExt_le rho
  dsimp only [gExt] at hmain
  rwa [ite_eq_left_iff.mpr fun h => absurd hrho h,
    frontierDualEReal_eq_coe_frontierDualValue hrho, EReal.coe_le_coe_iff] at hmain

/-- Exact recovery criterion (`thm:frontier-duality` (c)). -/
theorem frontierDual_eq_capped_iff {G : Type*} [Fintype G] {m : DecompressionModel G}
    {H rho : ℝ} (hH : (feasibleOutcomeSet m H).Nonempty) (hrho : rho ∈ cappedFeasibleDomain m H)
    {lamStar : ℝ} (hlamStar : 0 ≤ lamStar)
    (hatt : frontierDualValue m H rho = frontierScalarValue m H lamStar - lamStar * rho) :
    (frontierDualValue m H rho : WithTop ℝ) = frontierCappedValue m H rho ↔
      ∃ TStar RStar : ℝ,
        (TStar, RStar) ∈ feasibleOutcomeSet m H ∧ RStar ≤ rho ∧
        frontierCappedValue m H rho = (TStar : WithTop ℝ) ∧
        (∀ x ∈ feasibleOutcomeSet m H, TStar + lamStar * RStar ≤ x.1 + lamStar * x.2) ∧
        lamStar * (RStar - rho) = 0 := by
  conv_lhs => rw [frontierCappedValue_eq_coe hrho, WithTop.coe_eq_coe]
  constructor
  · intro heq
    obtain ⟨xStar, hxStar, hxStarR, hxStarT, _⟩ := exists_capped_optimum_outcome hrho
    obtain ⟨_, _, _, hJ_min⟩ := exists_scalar_optimum_outcome hH lamStar
    have hmul := mul_le_mul_of_nonneg_left hxStarR hlamStar
    have hJ_eq : xStar.1 + lamStar * xStar.2 = frontierScalarValue m H lamStar :=
      le_antisymm (by linarith) (hJ_min xStar hxStar)
    refine ⟨xStar.1, xStar.2, hxStar, hxStarR,
      by rw [frontierCappedValue_eq_coe hrho, hxStarT], fun x hx => hJ_eq ▸ hJ_min x hx,
      by linarith⟩
  · rintro ⟨TStar, RStar, hxStar, _, hC_eq, hmin, hcomp⟩
    obtain ⟨y, hy, hyJ, _⟩ := exists_scalar_optimum_outcome hH lamStar
    obtain ⟨_, _, _, hJ_min⟩ := exists_scalar_optimum_outcome hH lamStar
    have hJ_eq : TStar + lamStar * RStar = frontierScalarValue m H lamStar :=
      le_antisymm ((hmin y hy).trans hyJ.le) (hJ_min (TStar, RStar) hxStar)
    have hT_real : TStar = frontierCappedReal m H rho :=
      (WithTop.coe_eq_coe.mp ((frontierCappedValue_eq_coe hrho).symm.trans hC_eq)).symm
    linarith

/-- Deterministic duality gap and convex-combination lottery (`thm:frontier-duality` (d)). -/
theorem frontierDual_lottery_recovery {G : Type*} [Fintype G] {m : DecompressionModel G}
    {H rho lamStar T_minus R_minus T_plus R_plus : ℝ}
    (hH : (feasibleOutcomeSet m H).Nonempty) (_hlamStar : 0 < lamStar)
    (hatt : frontierDualValue m H rho = frontierScalarValue m H lamStar - lamStar * rho)
    (hm_mem : (T_minus, R_minus) ∈ feasibleOutcomeSet m H)
    (hp_mem : (T_plus, R_plus) ∈ feasibleOutcomeSet m H)
    (hm_opt : ∀ x ∈ feasibleOutcomeSet m H,
      T_minus + lamStar * R_minus ≤ x.1 + lamStar * x.2)
    (hp_opt : ∀ x ∈ feasibleOutcomeSet m H,
      T_plus + lamStar * R_plus ≤ x.1 + lamStar * x.2)
    (hRm : R_minus ≤ rho) (hRp : rho ≤ R_plus) (hRlt : R_minus < R_plus) :
    let theta := (R_plus - rho) / (R_plus - R_minus)
    theta ∈ Set.Icc 0 1 ∧
    theta * R_minus + (1 - theta) * R_plus = rho ∧
    theta * T_minus + (1 - theta) * T_plus = frontierDualValue m H rho ∧
    frontierCappedReal m H rho - (theta * T_minus + (1 - theta) * T_plus) =
      frontierCappedReal m H rho - frontierDualValue m H rho ∧
    0 ≤ frontierCappedReal m H rho - frontierDualValue m H rho := by
  intro theta; have hden : 0 < R_plus - R_minus := sub_pos.mpr hRlt
  obtain ⟨xJ, hxJ, hJ_eq, _⟩ := exists_scalar_optimum_outcome hH lamStar
  obtain ⟨_, _, _, hJ_min⟩ := exists_scalar_optimum_outcome hH lamStar
  have hm_eq : T_minus + lamStar * R_minus = frontierScalarValue m H lamStar :=
    le_antisymm ((hm_opt xJ hxJ).trans hJ_eq.le) (hJ_min _ hm_mem)
  have hp_eq : T_plus + lamStar * R_plus = frontierScalarValue m H lamStar :=
    le_antisymm ((hp_opt xJ hxJ).trans hJ_eq.le) (hJ_min _ hp_mem)
  have hrisk : theta * R_minus + (1 - theta) * R_plus = rho := by
    dsimp only [theta]; field_simp [hden.ne']; ring
  have htime : theta * T_minus + (1 - theta) * T_plus = frontierDualValue m H rho := by
    have h1 := calc
      theta * T_minus + (1 - theta) * T_plus + lamStar * rho
          = theta * (T_minus + lamStar * R_minus) + (1 - theta) * (T_plus + lamStar * R_plus) := by
            rw [← hrisk]; ring
      _ = frontierScalarValue m H lamStar := by rw [hm_eq, hp_eq]; ring
    linarith
  have hle := (frontierDual_le_capped hH rho).1
  rw [frontierCappedValue_eq_coe (mem_cappedFeasibleDomain_iff.mpr ⟨_, hm_mem, hRm⟩),
    WithTop.coe_le_coe] at hle
  exact ⟨⟨div_nonneg (sub_nonneg.mpr hRp) hden.le,
      (div_le_one hden).mpr (sub_le_sub_left hRm R_plus)⟩,
    hrisk, htime, by rw [htime], sub_nonneg.mpr hle⟩

end FrontierDuality

/-! ## Inert Fraction Ordering and Parameter Monotonicity (`lem:inert`, `prop:eta-w`) -/

section ParameterMonotonicity

/-- Constant-depth hold tissue trajectory `P^g(t)` from state `P` at depth `z` (`lem:inert`). -/
noncomputable def holdFlow {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 (fun i => tissueCoord (m.rateConst i) (P i) (fun _ => m.inspiredInert g z) t)

/-- Definitional formula for `holdFlow`. -/
theorem holdFlow_def {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) :
    holdFlow m g z P t = WithLp.toLp 2
      (fun i => tissueCoord (m.rateConst i) (P i) (fun _ => m.inspiredInert g z) t) := by
  unfold holdFlow; rfl

/-- Coordinatewise evaluation of `holdFlow`. -/
@[simp, grind =]
theorem holdFlow_apply {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) (i : Fin m.n) :
    holdFlow m g z P t i = tissueCoord (m.rateConst i) (P i) (fun _ => m.inspiredInert g z) t := by
  unfold holdFlow; rfl

/-- Componentwise tissue pressure monotonicity during a hold in inert fraction (`lem:inert`). -/
theorem holdFlow_le_of_inertFrac_le {G : Type*} (m : DecompressionModel G) {g₁ g₂ : G} {z t : ℝ}
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hFI : m.inertFrac g₁ ≤ m.inertFrac g₂)
    (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    holdFlow m g₁ z P t i ≤ holdFlow m g₂ z P t i := by
  rw [holdFlow_apply, holdFlow_apply, tissueCoord_const, tissueCoord_const]
  have hPinf : m.inspiredInert g₁ z ≤ m.inspiredInert g₂ z := by
    rw [inspiredInert_eq, inspiredInert_eq]
    exact mul_le_mul_of_nonneg_right hFI (m.ambientPressure_sub_w_pos hz).le
  have hexp : Real.exp (-m.rateConst i * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (by rw [neg_mul, neg_nonpos]; exact mul_nonneg (m.rateConst_pos i).le ht)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPinf) (sub_nonneg.mpr hexp)]

/-- Instantaneous oversaturation penalty monotonicity during a hold (`lem:inert`). -/
theorem holdRunningRisk_le_of_inertFrac_le {G : Type*} (m : DecompressionModel G) {g₁ g₂ : G}
    {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (hFI : m.inertFrac g₁ ≤ m.inertFrac g₂)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z (holdFlow m g₁ z P t) ≤ m.runningPenalty z (holdFlow m g₂ z P t) :=
  m.runningPenalty_mono_pressure hz fun i => holdFlow_le_of_inertFrac_le m hz ht hFI P i

/-- Replace the narcotic oxygen weight `η` while keeping all other primitives fixed
(`prop:eta-w` (a)). -/
def DecompressionModel.withEta {G : Type*} (m : DecompressionModel G) (eta' : ℝ)
    (heta' : eta' ∈ Set.Icc 0 1)
    (hfeas' : ∀ z ∈ Set.Icc 0 m.zMax, ∃ g : G,
      m.pMin ≤ m.fO2 g * (m.pSurf + m.gamma * z - m.w) ∧
      m.fO2 g * (m.pSurf + m.gamma * z - m.w) ≤ m.pMax ∧
      ((m.fN2 g + eta' * m.fO2 g) / (79 / 100 : ℝ) * (m.pSurf + m.gamma * z - m.w) +
        m.w - m.pSurf) / m.gamma ≤ m.endMax) : DecompressionModel G :=
  { m with eta := eta', heta := heta', hfeasible_nonempty := hfeas' }

/-- Unrestricted optimal scalarized value `J_λ*` over all relaxed profiles (`prop:eta-w`). -/
noncomputable def optimalScalarValue {G : Type*} [Fintype G] (m : DecompressionModel G)
    (lam : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v}

/-- Definitional formula for `optimalScalarValue`. -/
theorem optimalScalarValue_def {G : Type*} [Fintype G] (m : DecompressionModel G) (lam : ℝ) :
    optimalScalarValue m lam = sInf {v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v} := by
  unfold optimalScalarValue; rfl

/-- Increasing `η` (`η₁ ≤ η₂`) weakly increases `narFrac`, shrinks `IsFeasibleGas`, and weakly
increases `J_λ*` (`prop:eta-w` (a)). -/
theorem scalarInf_mono_eta {G : Type*} [Fintype G] (m : DecompressionModel G)
    {eta₁ eta₂ : ℝ} (heta₁ : eta₁ ∈ Set.Icc 0 1) (heta₂ : eta₂ ∈ Set.Icc 0 1)
    (hfeas₁ : ∀ z ∈ Set.Icc 0 m.zMax, ∃ g : G,
      m.pMin ≤ m.fO2 g * (m.pSurf + m.gamma * z - m.w) ∧
      m.fO2 g * (m.pSurf + m.gamma * z - m.w) ≤ m.pMax ∧
      ((m.fN2 g + eta₁ * m.fO2 g) / (79 / 100 : ℝ) * (m.pSurf + m.gamma * z - m.w) +
        m.w - m.pSurf) / m.gamma ≤ m.endMax)
    (hfeas₂ : ∀ z ∈ Set.Icc 0 m.zMax, ∃ g : G,
      m.pMin ≤ m.fO2 g * (m.pSurf + m.gamma * z - m.w) ∧
      m.fO2 g * (m.pSurf + m.gamma * z - m.w) ≤ m.pMax ∧
      ((m.fN2 g + eta₂ * m.fO2 g) / (79 / 100 : ℝ) * (m.pSurf + m.gamma * z - m.w) +
        m.w - m.pSurf) / m.gamma ≤ m.endMax)
    (h12 : eta₁ ≤ eta₂) {lam : ℝ} (hlam : 0 ≤ lam) :
    let m₁ := m.withEta eta₁ heta₁ hfeas₁
    let m₂ := m.withEta eta₂ heta₂ hfeas₂
    (∀ g, m₁.narFrac g ≤ m₂.narFrac g) ∧
    (∀ z, 0 ≤ z → ∀ g, m₂.IsFeasibleGas z g → m₁.IsFeasibleGas z g) ∧
    optimalScalarValue m₁ lam ≤ optimalScalarValue m₂ lam := by
  intro m₁ m₂
  have hnar : ∀ g, m₁.narFrac g ≤ m₂.narFrac g := fun g => by
    rw [narFrac_eq, narFrac_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h12 (m.hfO2_nonneg g))
  have hsub : ∀ z, 0 ≤ z → ∀ g, m₂.IsFeasibleGas z g → m₁.IsFeasibleGas z g := by
    intro z hz g hg; rw [isFeasibleGas_iff_eq] at hg ⊢
    refine ⟨hg.1, hg.2.1, le_trans ?_ hg.2.2⟩
    refine div_le_div_of_nonneg_right (sub_le_sub_right (add_le_add ?_ le_rfl) _) m.hgamma.le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h12 (m.hfO2_nonneg g))) (by norm_num))
      (m.ambientPressure_sub_w_pos hz).le
  refine ⟨hnar, hsub, ?_⟩
  rw [optimalScalarValue_def, optimalScalarValue_def]
  have hbdd₁ : BddBelow {v : ℝ | ∃ p : RelaxedProfile m₁, p.scalarCost lam = v} :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam)⟩
  refine le_csInf ⟨(noHoldRelaxed m₂).scalarCost lam, noHoldRelaxed m₂, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have hsupp₁ : ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon),
      ∀ g, ¬ m₁.IsFeasibleGas (p.z t) g → p.alpha t g = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, p.halpha_supp] with t ht hsupp g hnot
    exact hsupp g fun h2 => hnot (hsub (p.z t) (p.hz_range t ht).1 g h2)
  exact csInf_le hbdd₁ ⟨{ p with halpha_supp := hsupp₁ }, rfl⟩

/-- Inspired inert gas partial pressure `P_∞(g, z; w')` at water vapour offset `w'`. -/
def inspiredInertAtW {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ) : ℝ :=
  m.inertFrac g * (m.ambientPressure z - w')

/-- Definitional formula for `inspiredInertAtW`. -/
theorem inspiredInertAtW_def {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ) :
    inspiredInertAtW m w' g z = m.inertFrac g * (m.ambientPressure z - w') := by
  unfold inspiredInertAtW; rfl

/-- Constant-depth hold tissue state under `w'`. -/
noncomputable def holdFlowAtW {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 (fun i =>
    tissueCoord (m.rateConst i) (P i) (fun _ => inspiredInertAtW m w' g z) t)

/-- Definitional formula for `holdFlowAtW`. -/
theorem holdFlowAtW_def {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) :
    holdFlowAtW m w' g z P t = WithLp.toLp 2 (fun i =>
      tissueCoord (m.rateConst i) (P i) (fun _ => inspiredInertAtW m w' g z) t) := by
  unfold holdFlowAtW; rfl

/-- Coordinatewise evaluation of `holdFlowAtW`. -/
@[simp, grind =]
theorem holdFlowAtW_apply {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) (i : Fin m.n) :
    holdFlowAtW m w' g z P t i =
      tissueCoord (m.rateConst i) (P i) (fun _ => inspiredInertAtW m w' g z) t := by
  unfold holdFlowAtW; rfl

/-- Relaxed driving input along `p` evaluated at water vapour parameter `w'`. -/
@[expose] def relaxedDrivingInputAtW {G : Type*} [Fintype G] (m : DecompressionModel G) (w' : ℝ)
    (p : RelaxedProfile m) (t : ℝ) : ℝ :=
  ∑ g : G, p.alpha t g * inspiredInertAtW m w' g (p.z t)

/-- Definitional formula for `relaxedDrivingInputAtW`. -/
theorem relaxedDrivingInputAtW_def {G : Type*} [Fintype G] (m : DecompressionModel G) (w' : ℝ)
    (p : RelaxedProfile m) (t : ℝ) :
    relaxedDrivingInputAtW m w' p t =
      ∑ g : G, p.alpha t g * inspiredInertAtW m w' g (p.z t) :=
  rfl

/-- Tissue state along `p` evaluated at water vapour parameter `w'`. -/
@[expose] noncomputable def relaxedTissueStateAtW {G : Type*} [Fintype G]
    (m : DecompressionModel G) (w' : ℝ) (p : RelaxedProfile m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m.n) :=
  m.tissuePath (relaxedDrivingInputAtW m w' p) t

/-- Definitional formula for `relaxedTissueStateAtW`. -/
theorem relaxedTissueStateAtW_def {G : Type*} [Fintype G] (m : DecompressionModel G) (w' : ℝ)
    (p : RelaxedProfile m) (t : ℝ) :
    relaxedTissueStateAtW m w' p t = m.tissuePath (relaxedDrivingInputAtW m w' p) t :=
  rfl

/-- Total risk along `p` evaluated at water vapour parameter `w'`. -/
@[expose] noncomputable def relaxedTotalRiskAtW {G : Type*} [Fintype G] (m : DecompressionModel G)
    (w' : ℝ) (p : RelaxedProfile m) : ℝ :=
  (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (relaxedTissueStateAtW m w' p t)) +
    m.psi (relaxedTissueStateAtW m w' p p.horizon)

/-- Definitional formula for `relaxedTotalRiskAtW`. -/
theorem relaxedTotalRiskAtW_def {G : Type*} [Fintype G] (m : DecompressionModel G) (w' : ℝ)
    (p : RelaxedProfile m) :
    relaxedTotalRiskAtW m w' p =
      (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (relaxedTissueStateAtW m w' p t)) +
        m.psi (relaxedTissueStateAtW m w' p p.horizon) :=
  rfl

/-- Scalarized cost along `p` at water vapour parameter `w'`. -/
@[expose] noncomputable def relaxedScalarCostAtW {G : Type*} [Fintype G] (m : DecompressionModel G)
    (w' : ℝ) (p : RelaxedProfile m) (lam : ℝ) : ℝ :=
  p.horizon + lam * relaxedTotalRiskAtW m w' p

/-- Definitional formula for `relaxedScalarCostAtW`. -/
theorem relaxedScalarCostAtW_def {G : Type*} [Fintype G] (m : DecompressionModel G) (w' : ℝ)
    (p : RelaxedProfile m) (lam : ℝ) :
    relaxedScalarCostAtW m w' p lam = p.horizon + lam * relaxedTotalRiskAtW m w' p :=
  rfl

/-- Optimal scalarized value at `w'` with feasible gas sets frozen (`prop:eta-w` (b)). -/
noncomputable def frozenScalarInfW {G : Type*} [Fintype G] (m : DecompressionModel G)
    (w' lam : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p : RelaxedProfile m, relaxedScalarCostAtW m w' p lam = v}

/-- Definitional formula for `frozenScalarInfW`. -/
theorem frozenScalarInfW_def {G : Type*} [Fintype G] (m : DecompressionModel G) (w' lam : ℝ) :
    frozenScalarInfW m w' lam =
      sInf {v : ℝ | ∃ p : RelaxedProfile m, relaxedScalarCostAtW m w' p lam = v} := by
  unfold frozenScalarInfW; rfl

private lemma relaxedDrivingInputAtW_int {G : Type*} [Fintype G] (m : DecompressionModel G)
    (w' : ℝ) (_hw' : w' < m.pSurf) (p : RelaxedProfile m) :
    IntervalIntegrable (relaxedDrivingInputAtW m w' p) volume 0 p.horizon := by
  set Q := m.ambientPressure m.zMax - w'
  have hlin : ContinuousOn (fun t => m.pSurf + m.gamma * p.z t - w') (Set.Icc 0 p.horizon) :=
    (continuousOn_const.fun_add (continuousOn_const.fun_mul p.z_continuousOn)).fun_sub
      continuousOn_const
  have hmeas : AEStronglyMeasurable (relaxedDrivingInputAtW m w' p)
      (volume.restrict (Set.Ioc 0 p.horizon)) := by
    rw [show relaxedDrivingInputAtW m w' p = fun t =>
        ∑ g : G, p.alpha t g * (m.inertFrac g * (m.pSurf + m.gamma * p.z t - w')) from
      funext fun t => by
        simp [relaxedDrivingInputAtW_def, inspiredInertAtW_def, ambientPressure_eq]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun g _ =>
      (p.halpha_meas g).aestronglyMeasurable.mul
        (((continuousOn_const.fun_mul hlin).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc)
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Q)) hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg,
    (ae_restrict_iff' measurableSet_Icc).mp p.halpha_sum] with t hnn hsum ht
  have hm := Set.Ioc_subset_Icc_self ht
  have hz_nn : 0 ≤ m.ambientPressure (p.z t) - w' := by
    rw [ambientPressure_eq]; nlinarith [m.hgamma, (p.hz_range t hm).1]
  have hz_le : m.ambientPressure (p.z t) - w' ≤ Q :=
    sub_le_sub_right (m.ambientPressure_mono (p.hz_range t hm).2) w'
  rw [relaxedDrivingInputAtW_def, Real.norm_of_nonneg (Finset.sum_nonneg fun g _ => by
    rw [inspiredInertAtW_def]
    exact mul_nonneg (hnn hm g) (mul_nonneg (m.inertFrac_nonneg g) hz_nn))]
  calc
    ∑ g : G, p.alpha t g * inspiredInertAtW m w' g (p.z t)
        ≤ ∑ g : G, p.alpha t g * Q := Finset.sum_le_sum fun g _ => by
          rw [inspiredInertAtW_def]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (m.inertFrac_le_one g) hz_nn).trans (by simpa using hz_le))
            (hnn hm g)
    _ = Q := by rw [← Finset.sum_mul, hsum hm, one_mul]

private lemma relaxedTissueStateAtW_nonneg {G : Type*} [Fintype G] (m : DecompressionModel G)
    (w' : ℝ) (_hw' : w' < m.pSurf) (p : RelaxedProfile m) :
    relaxedTissueStateAtW m w' p p.horizon ∈ ODE.nonnegOrthant (Fin m.n) := by
  rw [relaxedTissueStateAtW_def]
  refine m.tissuePath_mem_nonnegOrthant p.hhorizon ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg] with s hnn hs
  rw [relaxedDrivingInputAtW_def]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (hnn hs g) ?_
  rw [inspiredInertAtW_def, ambientPressure_eq]
  exact mul_nonneg (m.inertFrac_nonneg g) (by nlinarith [m.hgamma, (p.hz_range s hs).1])

private lemma runningPenalty_atW_intervalIntegrable {G : Type*} [Fintype G]
    (m : DecompressionModel G) (w' : ℝ) (hw' : w' < m.pSurf) (p : RelaxedProfile m) :
    IntervalIntegrable (fun t => m.runningPenalty (p.z t) (relaxedTissueStateAtW m w' p t))
      volume 0 p.horizon := by
  have hP : ContinuousOn (relaxedTissueStateAtW m w' p) (Set.Icc 0 p.horizon) := by
    rw [show relaxedTissueStateAtW m w' p = m.tissuePath (relaxedDrivingInputAtW m w' p) from
      funext fun t => relaxedTissueStateAtW_def m w' p t]
    exact Set.uIcc_of_le p.hhorizon ▸
      m.tissuePath_continuousOn (relaxedDrivingInputAtW_int m w' hw' p)
  exact (Set.uIcc_of_le p.hhorizon ▸ m.runningPenalty_continuousOn.comp
    (p.z_continuousOn.prodMk hP)
      fun t ht => ⟨(p.hz_range t ht).1, Set.mem_univ _⟩).intervalIntegrable

/-- Under frozen feasible gas sets, increasing `w` decreases `P_∞`, hold tissue pressures, and
hold running risk (`prop:eta-w` (b)). -/
theorem holdFlow_antitone_w {G : Type*} (m : DecompressionModel G) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂)
    (g : G) (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) {t : ℝ} (ht : 0 ≤ t) :
    inspiredInertAtW m w₂ g z ≤ inspiredInertAtW m w₁ g z ∧
    (∀ i : Fin m.n, holdFlowAtW m w₂ g z P t i ≤ holdFlowAtW m w₁ g z P t i) ∧
    (0 ≤ z → m.runningPenalty z (holdFlowAtW m w₂ g z P t) ≤
      m.runningPenalty z (holdFlowAtW m w₁ g z P t)) := by
  have hP : inspiredInertAtW m w₂ g z ≤ inspiredInertAtW m w₁ g z := by
    rw [inspiredInertAtW_def, inspiredInertAtW_def]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hw _) (m.inertFrac_nonneg g)
  have hflow : ∀ j : Fin m.n, holdFlowAtW m w₂ g z P t j ≤ holdFlowAtW m w₁ g z P t j := fun j => by
    rw [holdFlowAtW_apply, holdFlowAtW_apply, tissueCoord_const, tissueCoord_const]
    have hexp : Real.exp (-m.rateConst j * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by rw [neg_mul, neg_nonpos]; exact mul_nonneg (m.rateConst_pos j).le ht)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hP) (sub_nonneg.mpr hexp)]
  exact ⟨hP, hflow, fun hz => m.runningPenalty_mono_pressure hz hflow⟩

/-- Under frozen feasible gas sets `m.IsFeasibleGas`, increasing `w` weakly reduces tissue pressure,
total risk along any fixed relaxed profile, and optimal scalarized value `J_λ*` (`prop:eta-w` (b)).
-/
theorem scalarInf_antitone_w_of_frozen_gas {G : Type*} [Fintype G] (m : DecompressionModel G)
    {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) (hw₂ : w₂ < m.pSurf) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ (p : RelaxedProfile m) (t : ℝ), t ∈ Set.Icc 0 p.horizon → ∀ i : Fin m.n,
      relaxedTissueStateAtW m w₂ p t i ≤ relaxedTissueStateAtW m w₁ p t i) ∧
    (∀ p : RelaxedProfile m, relaxedTotalRiskAtW m w₂ p ≤ relaxedTotalRiskAtW m w₁ p) ∧
    frozenScalarInfW m w₂ lam ≤ frozenScalarInfW m w₁ lam := by
  have hw₁ : w₁ < m.pSurf := hw.trans_lt hw₂
  have hstate : ∀ (p : RelaxedProfile m) (t : ℝ), t ∈ Set.Icc 0 p.horizon → ∀ i : Fin m.n,
      relaxedTissueStateAtW m w₂ p t i ≤ relaxedTissueStateAtW m w₁ p t i := fun p t ht i => by
    rw [relaxedTissueStateAtW_def, relaxedTissueStateAtW_def, m.tissuePath_apply,
      m.tissuePath_apply]
    refine tissueCoord_mono ht.1 (m.rateConst_pos i).le
      ((relaxedDrivingInputAtW_int m w₂ hw₂ p).mono_set
        (Set.uIcc_of_le p.hhorizon ▸ Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2))
      ((relaxedDrivingInputAtW_int m w₁ hw₁ p).mono_set
        (Set.uIcc_of_le p.hhorizon ▸ Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2))
      le_rfl ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg] with s hnn hs
    rw [relaxedDrivingInputAtW_def, relaxedDrivingInputAtW_def]
    exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (holdFlow_antitone_w m hw g (p.z s) m.pInit le_rfl).1 (hnn ⟨hs.1, hs.2.trans ht.2⟩ g)
  have hrisk : ∀ p : RelaxedProfile m,
      relaxedTotalRiskAtW m w₂ p ≤ relaxedTotalRiskAtW m w₁ p := fun p => by
    rw [relaxedTotalRiskAtW_def, relaxedTotalRiskAtW_def]
    exact add_le_add (intervalIntegral.integral_mono_on p.hhorizon
      (runningPenalty_atW_intervalIntegrable m w₂ hw₂ p)
      (runningPenalty_atW_intervalIntegrable m w₁ hw₁ p)
      fun t ht => m.runningPenalty_mono_pressure (p.hz_range t ht).1 (hstate p t ht))
      (m.hpsi_mono _ _ (relaxedTissueStateAtW_nonneg m w₂ hw₂ p)
        (hstate p p.horizon (Set.right_mem_Icc.mpr p.hhorizon)))
  refine ⟨hstate, hrisk, ?_⟩
  rw [frozenScalarInfW_def, frozenScalarInfW_def]
  have hbdd₂ : BddBelow {v : ℝ | ∃ p : RelaxedProfile m, relaxedScalarCostAtW m w₂ p lam = v} :=
    ⟨0, fun _ ⟨p, hp⟩ => by
      rw [← hp, relaxedScalarCostAtW_def, relaxedTotalRiskAtW_def]
      have h1 := intervalIntegral.integral_nonneg (μ := volume) p.hhorizon fun t _ =>
        m.runningPenalty_nonneg (p.z t) (relaxedTissueStateAtW m w₂ p t)
      have h2 := m.hpsi_nonneg _ (relaxedTissueStateAtW_nonneg m w₂ hw₂ p)
      exact add_nonneg p.hhorizon (mul_nonneg hlam (add_nonneg h1 h2))⟩
  refine le_csInf ⟨relaxedScalarCostAtW m w₁ (noHoldRelaxed m) lam, noHoldRelaxed m, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact (csInf_le hbdd₂ ⟨p, rfl⟩).trans (by
    rw [relaxedScalarCostAtW_def, relaxedScalarCostAtW_def]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrisk p) hlam))

/-- Equivalent narcotic depth `END(g, z; w')` viewed as a function of water vapour offset `w'`. -/
noncomputable def endDepthAtW {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G)
    (z : ℝ) : ℝ :=
  (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - w') + w' - m.pSurf) / m.gamma

/-- Definitional formula for `endDepthAtW`. -/
theorem endDepthAtW_def {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ) :
    endDepthAtW m w' g z =
      (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - w') + w' - m.pSurf) / m.gamma := by
  unfold endDepthAtW; rfl

/-- Alveolar oxygen partial pressure `ppO_2(g, z; w')` viewed as a function of `w'`. -/
def ppO2AtW {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ) : ℝ :=
  m.fO2 g * (m.ambientPressure z - w')

/-- Definitional formula for `ppO2AtW`. -/
theorem ppO2AtW_def {G : Type*} (m : DecompressionModel G) (w' : ℝ) (g : G) (z : ℝ) :
    ppO2AtW m w' g z = m.fO2 g * (m.ambientPressure z - w') := by
  unfold ppO2AtW; rfl

/-- Exact affine decomposition of `END(g, z; w')` and exact derivative with respect to `w'`
(`prop:eta-w` (c)). -/
theorem hasDerivAt_endDepth_w {G : Type*} (m : DecompressionModel G) (g : G) (z w' : ℝ) :
    endDepthAtW m w' g z =
      (m.narFrac g / (79 / 100 : ℝ)) * z +
        (m.narFrac g - 79 / 100) / ((79 / 100 : ℝ) * m.gamma) * (m.pSurf - w') ∧
    HasDerivAt (fun x => endDepthAtW m x g z)
      (-(m.narFrac g - 79 / 100) / ((79 / 100 : ℝ) * m.gamma)) w' := by
  have heq : ∀ x : ℝ, endDepthAtW m x g z =
      (m.narFrac g / (79 / 100 : ℝ)) * z +
        (m.narFrac g - 79 / 100) / ((79 / 100 : ℝ) * m.gamma) * (m.pSurf - x) := fun x => by
    rw [endDepthAtW_def, ambientPressure_eq]; field_simp [m.hgamma.ne']; ring
  have hd := (((hasDerivAt_const w' m.pSurf).sub (hasDerivAt_id' w')).const_mul
    ((m.narFrac g - 79 / 100) / ((79 / 100 : ℝ) * m.gamma))).const_add
    ((m.narFrac g / (79 / 100 : ℝ)) * z)
  rw [show (m.narFrac g - 79 / 100) / ((79 / 100 : ℝ) * m.gamma) * (0 - 1) =
      -(m.narFrac g - 79 / 100) / ((79 / 100 : ℝ) * m.gamma) by ring] at hd
  exact ⟨heq w', hd.congr_of_eventuallyEq (Eventually.of_forall heq)⟩

/-- Sign of `END` change in `w`: increasing `w` lowers `END` when `F_nar(g) > 0.79` and raises
`END` when `F_nar(g) < 0.79` (`prop:eta-w` (c)). -/
theorem endDepthAtW_strict_mono_anti {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ)
    {w₁ w₂ : ℝ} (hw : w₁ < w₂) :
    (79 / 100 < m.narFrac g → endDepthAtW m w₂ g z < endDepthAtW m w₁ g z) ∧
    (m.narFrac g < 79 / 100 → endDepthAtW m w₁ g z < endDepthAtW m w₂ g z) := by
  have h1 := (hasDerivAt_endDepth_w m g z w₁).1; have h2 := (hasDerivAt_endDepth_w m g z w₂).1
  have hden : 0 < (79 / 100 : ℝ) * m.gamma := mul_pos (by norm_num) m.hgamma
  exact ⟨fun hgt => by rw [h1, h2]; nlinarith [div_pos (sub_pos.mpr hgt) hden],
    fun hlt => by rw [h1, h2]; nlinarith [div_neg_of_neg_of_pos (sub_neg.mpr hlt) hden]⟩

/-- Derivative and monotonicity of `ppO_2(g, z; w')` in `w'` (`prop:eta-w` (c)). -/
theorem hasDerivAt_ppO2_w {G : Type*} (m : DecompressionModel G) (g : G) (z w' : ℝ) :
    HasDerivAt (fun x => ppO2AtW m x g z) (-m.fO2 g) w' ∧
    (∀ {w₁ w₂ : ℝ}, w₁ ≤ w₂ → ppO2AtW m w₂ g z ≤ ppO2AtW m w₁ g z) ∧
    (0 < m.fO2 g → ∀ {w₁ w₂ : ℝ}, w₁ < w₂ → ppO2AtW m w₂ g z < ppO2AtW m w₁ g z) := by
  have hd := ((hasDerivAt_const w' (m.ambientPressure z)).sub (hasDerivAt_id' w')).const_mul
    (m.fO2 g)
  rw [show m.fO2 g * (0 - 1) = -m.fO2 g by ring] at hd
  refine ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun x => (ppO2AtW_def m x g z).symm),
    fun {w₁ w₂} hw => ?_, fun hf {w₁ w₂} hw => ?_⟩ <;>
    [rw [ppO2AtW_def, ppO2AtW_def]; rw [ppO2AtW_def, ppO2AtW_def]]
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hw _) (m.hfO2_nonneg g)
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_left hw _) hf

private noncomputable def mkWitnessModel (wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1 : ℝ)
    (hw : wVal ∈ Set.Ioo 0 1 := by norm_num)
    (hp : 0 < pMinVal ∧ pMinVal ≤ pMaxVal := by norm_num)
    (heta : etaVal ∈ Set.Icc 0 1 := by norm_num)
    (hend : endMaxVal ∈ Set.Icc 0 30 := by norm_num)
    (hf0 : f0 ∈ Set.Icc 0 1 := by norm_num)
    (hf1n1 : 0 ≤ f1 ∧ 0 ≤ n1 ∧ f1 + n1 ≤ 1 := by norm_num)
    (hg0 : pMinVal ≤ f0 * (1 - wVal) ∧ f0 * (4 - wVal) ≤ pMaxVal ∧
      ((etaVal * f0) / (79 / 100 : ℝ) * (4 - wVal) + wVal - 1) / (1 / 10 : ℝ) ≤ endMaxVal := by
        norm_num) :
    DecompressionModel (Fin 2) :=
  { pSurf := 1, hpSurf := by norm_num, gamma := 1 / 10, hgamma := by norm_num,
    w := wVal, hw_pos := hw.1, hw_lt := hw.2, zMax := 30, hzMax := by norm_num,
    fO2 := ![f0, f1], fN2 := ![0, n1], fHe := ![1 - f0, 1 - f1 - n1],
    hfO2_nonneg := fun g => by fin_cases g <;> [exact hf0.1; exact hf1n1.1],
    hfN2_nonneg := fun g => by fin_cases g <;> [exact le_rfl; exact hf1n1.2.1],
    hfHe_nonneg := fun g => by fin_cases g <;> dsimp <;> linarith [hf0.2, hf1n1.2.2],
    hfrac_sum := fun g => by fin_cases g <;> dsimp <;> ring,
    pMin := pMinVal, pMax := pMaxVal, hpMin := hp.1, hpMin_le := hp.2,
    eta := etaVal, heta := heta, endMax := endMaxVal, hendMax := hend,
    hfeasible_nonempty := fun z hz => ⟨0, by
      dsimp
      have h1 : 1 + 1 / 10 * z - wVal ≤ 4 - wVal := by linarith [hz.2]
      have h2 : 0 ≤ etaVal * f0 := mul_nonneg heta.1 hf0.1
      refine ⟨by nlinarith [hz.1, hf0.1, hg0.1], by nlinarith [hz.2, hf0.1, hg0.2.1], ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h1 (div_nonneg h2 (by norm_num : (0 : ℝ) ≤ 79 / 100)),
        hg0.2.2]⟩,
    n := 1, tau := fun _ => 10, htau_pos := fun _ => by norm_num,
    a := fun _ => 1, b := fun _ => 1,
    ha_pos := fun _ => by norm_num, hb_pos := fun _ => by norm_num, hb_le := fun _ => by norm_num,
    pInit := 0, hpInit_nonneg := fun _ => le_rfl, zStart := 10, hzStart := by norm_num,
    zExit := 1, hzExit_pos := by norm_num, hzExit_le := by norm_num,
    zDotMax := 10, hzDotMax := by norm_num,
    phi := fun _ s => s, hphi_nonneg := fun _ _ hs => hs,
    hphi_convex := fun _ => convexOn_id (convex_Ici 0), hphi_mono := fun _ => monotoneOn_id,
    hphi_lip := fun _ => LipschitzWith.id.locallyLipschitz.locallyLipschitzOn,
    hphi_zero := fun _ => rfl,
    psi := fun _ => 0, hpsi_nonneg := fun _ _ => le_rfl, hpsi_cont := continuousOn_const,
    hpsi_lip := (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn,
    hpsi_mono := fun _ _ _ _ => le_rfl }

private lemma mkWitnessModel_w {wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1 : ℝ}
    {hw hp heta hend hf0 hf1n1 hg0} :
    (mkWitnessModel wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1
      hw hp heta hend hf0 hf1n1 hg0).w = wVal := rfl

private lemma mkWitnessModel_narFrac {wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1 : ℝ}
    {hw hp heta hend hf0 hf1n1 hg0} (g : Fin 2) :
    (mkWitnessModel wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1
      hw hp heta hend hf0 hf1n1 hg0).narFrac g =
      (![0, n1] : Fin 2 → ℝ) g + etaVal * (![f0, f1] : Fin 2 → ℝ) g := rfl

private lemma mkWitnessModel_endDepth {wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1 : ℝ}
    {hw hp heta hend hf0 hf1n1 hg0} (g : Fin 2) (z : ℝ) :
    (mkWitnessModel wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1
      hw hp heta hend hf0 hf1n1 hg0).endDepth g z =
      ((![0, n1] g + etaVal * ![f0, f1] g) / (79 / 100 : ℝ) *
        (1 + 1 / 10 * z - wVal) + wVal - 1) / (1 / 10 : ℝ) := rfl

private lemma mkWitnessModel_isFeasibleGas_one_iff
    {wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1 : ℝ} {hw hp heta hend hf0 hf1n1 hg0}
    {z : ℝ} :
    (mkWitnessModel wVal pMinVal pMaxVal etaVal endMaxVal f0 f1 n1
      hw hp heta hend hf0 hf1n1 hg0).IsFeasibleGas z 1 ↔
      pMinVal ≤ f1 * (1 + 1 / 10 * z - wVal) ∧
      f1 * (1 + 1 / 10 * z - wVal) ≤ pMaxVal ∧
      ((n1 + etaVal * f1) / (79 / 100 : ℝ) *
        (1 + 1 / 10 * z - wVal) + wVal - 1) / (1 / 10 : ℝ) ≤ endMaxVal := by
  rw [isFeasibleGas_iff_eq]; rfl

/-- Two `DecompressionModel` instances agree on all environmental, gas-mixture, and
feasibility-window parameters other than alveolar water-vapour pressure `w` (`prop:eta-w` (c)). -/
@[expose] def SameNonWPrimitives {G : Type*} (m₁ m₂ : DecompressionModel G) : Prop :=
  m₁.pSurf = m₂.pSurf ∧ m₁.gamma = m₂.gamma ∧ m₁.zMax = m₂.zMax ∧
  m₁.fO2 = m₂.fO2 ∧ m₁.fN2 = m₂.fN2 ∧ m₁.fHe = m₂.fHe ∧
  m₁.pMin = m₂.pMin ∧ m₁.pMax = m₂.pMax ∧ m₁.eta = m₂.eta ∧ m₁.endMax = m₂.endMax

/-- Explicit witness models and gases demonstrating non-monotonicity under recomputed
feasibility windows when `w` increases from `w₁ = 1/20` to `w₂ = 3/20` while all other
primitives remain fixed (`prop:eta-w` (c)). -/
theorem eta_w_recomputed_feasibility_nonmonotone_witness :
    (∃ m₁ m₂ : DecompressionModel (Fin 2), SameNonWPrimitives m₁ m₂ ∧ m₁.w < m₂.w ∧
      (∀ g, 79 / 100 < m₁.narFrac g → m₂.endDepth g 14 < m₁.endDepth g 14) ∧
      ¬ m₁.IsFeasibleGas 14 1 ∧ m₂.IsFeasibleGas 14 1) ∧
    (∃ m₁ m₂ : DecompressionModel (Fin 2), SameNonWPrimitives m₁ m₂ ∧ m₁.w < m₂.w ∧
      79 / 100 > m₁.narFrac 1 ∧ m₁.endDepth 1 29 < m₂.endDepth 1 29 ∧
      m₁.IsFeasibleGas 29 1 ∧ ¬ m₂.IsFeasibleGas 29 1) ∧
    (∃ m₁ m₂ : DecompressionModel (Fin 2), SameNonWPrimitives m₁ m₂ ∧ m₁.w < m₂.w ∧
      ¬ m₁.IsFeasibleGas 30 1 ∧ m₂.IsFeasibleGas 30 1) ∧
    (∃ m₁ m₂ : DecompressionModel (Fin 2), SameNonWPrimitives m₁ m₂ ∧ m₁.w < m₂.w ∧
      m₁.IsFeasibleGas 0 1 ∧ ¬ m₂.IsFeasibleGas 0 1) := by
  let mA1 := mkWitnessModel (1 / 20) (1 / 5) 5 1 20 (1 / 2) (1 / 2) (1 / 2)
  let mA2 := mkWitnessModel (3 / 20) (1 / 5) 5 1 20 (1 / 2) (1 / 2) (1 / 2)
  let mB1 := mkWitnessModel (1 / 20) (1 / 5) 5 0 15 (1 / 2) (1 / 2) (1 / 2)
  let mB2 := mkWitnessModel (3 / 20) (1 / 5) 5 0 15 (1 / 2) (1 / 2) (1 / 2)
  let mC1 := mkWitnessModel (1 / 20) (1 / 5) (39 / 20) 0 30 (2 / 5) (1 / 2) 0
  let mC2 := mkWitnessModel (3 / 20) (1 / 5) (39 / 20) 0 30 (2 / 5) (1 / 2) 0
  let mD1 := mkWitnessModel (1 / 20) (9 / 20) 5 0 30 (3 / 5) (1 / 2) 0
  let mD2 := mkWitnessModel (3 / 20) (9 / 20) 5 0 30 (3 / 5) (1 / 2) 0
  refine ⟨⟨mA1, mA2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by rw [mkWitnessModel_w, mkWitnessModel_w]; norm_num, fun g hg => ?_,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num⟩,
      ⟨mB1, mB2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by rw [mkWitnessModel_w, mkWitnessModel_w]; norm_num,
        by rw [mkWitnessModel_narFrac]; norm_num,
        by rw [mkWitnessModel_endDepth, mkWitnessModel_endDepth]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num⟩,
      ⟨mC1, mC2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by rw [mkWitnessModel_w, mkWitnessModel_w]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num⟩,
      ⟨mD1, mD2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by rw [mkWitnessModel_w, mkWitnessModel_w]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num,
        by rw [mkWitnessModel_isFeasibleGas_one_iff]; norm_num⟩⟩
  rw [mkWitnessModel_narFrac] at hg; rw [mkWitnessModel_endDepth, mkWitnessModel_endDepth]
  fin_cases g <;> [norm_num at hg; norm_num]

end ParameterMonotonicity

/-! ## Transit Risk Bounds (`lem:transit`) -/

section TransitRiskBounds

/-- Boundedness and nonnegativity of `r̄` over a compact reachable subset (`lem:transit`). -/
theorem exists_runningPenalty_sup_compact {G : Type*} (m : DecompressionModel G)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin m.n))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ) :
    let rBar := sSup ((fun zp : ℝ × EuclideanSpace ℝ (Fin m.n) => m.runningPenalty zp.1 zp.2) '' K)
    0 ≤ rBar ∧ ∀ zp ∈ K, m.runningPenalty zp.1 zp.2 ≤ rBar := by
  intro rBar
  have hbdd := hK_comp.bddAbove_image (m.runningPenalty_continuousOn.mono hK_sub)
  obtain ⟨zp₀, hzp₀⟩ := hK_ne
  have hle : ∀ zp ∈ K, m.runningPenalty zp.1 zp.2 ≤ rBar := fun zp hzp =>
    le_csSup hbdd ⟨zp, hzp, rfl⟩
  exact ⟨(m.runningPenalty_nonneg zp₀.1 zp₀.2).trans (hle zp₀ hzp₀), hle⟩

/-- Single max-rate ascent edge risk and scalarized cost bounds (`lem:transit`). -/
theorem transitRunningRisk_edge_bound {G : Type*} (m : DecompressionModel G)
    (p : DepthTrajectory m 0) (P : ℝ → EuclideanSpace ℝ (Fin m.n)) {t₁ t₂ rBar : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 p.horizon) (ht₂ : t₂ ∈ Set.Icc 0 p.horizon) (ht : t₁ ≤ t₂)
    (hmax : ∀ᵐ t ∂volume.restrict (Set.Icc t₁ t₂), deriv p.z t = -m.zDotMax)
    (hint : IntervalIntegrable (fun t => m.runningPenalty (p.z t) (P t)) volume t₁ t₂)
    (hr : ∀ t ∈ Set.Icc t₁ t₂, m.runningPenalty (p.z t) (P t) ≤ rBar) :
    t₂ - t₁ = (p.z t₁ - p.z t₂) / m.zDotMax ∧
    ∫ t in t₁..t₂, m.runningPenalty (p.z t) (P t) ≤ rBar * (p.z t₁ - p.z t₂) / m.zDotMax ∧
    (∀ {lam : ℝ}, 0 ≤ lam →
      (t₂ - t₁) + lam * ∫ t in t₁..t₂, m.runningPenalty (p.z t) (P t) ≤
        (1 + lam * rBar) * (p.z t₁ - p.z t₂) / m.zDotMax) := by
  have hdz : ∫ s in t₁..t₂, deriv p.z s = p.z t₂ - p.z t₁ :=
    (p.hz_ac.mono (Set.uIcc_of_le ht ▸ Set.uIcc_of_le p.hhorizon ▸
      Set.Icc_subset_Icc ht₁.1 ht₂.2)).integral_eq_sub_of_ae_hasDerivAt (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_rate] with s hs hm
        exact (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)
  have hcon : ∫ s in t₁..t₂, deriv p.z s = -m.zDotMax * (t₂ - t₁) := by
    have h1 := intervalIntegral.integral_congr_ae (μ := volume) (a := t₁) (b := t₂)
      (f := deriv p.z) (g := fun _ => -m.zDotMax) (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hmax] with s hs hm
        exact hs (Set.Ioc_subset_Icc_self (Set.uIoc_of_le ht ▸ hm)))
    rw [h1, intervalIntegral.integral_const, smul_eq_mul]; ring
  have htime : t₂ - t₁ = (p.z t₁ - p.z t₂) / m.zDotMax := by
    rw [eq_div_iff m.hzDotMax.ne']; linarith
  have hrisk : ∫ t in t₁..t₂, m.runningPenalty (p.z t) (P t) ≤
      rBar * (p.z t₁ - p.z t₂) / m.zDotMax := by
    have hmono := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const hr
    rw [intervalIntegral.integral_const, smul_eq_mul, htime] at hmono
    linarith [show (p.z t₁ - p.z t₂) / m.zDotMax * rBar =
      rBar * (p.z t₁ - p.z t₂) / m.zDotMax by ring]
  refine ⟨htime, hrisk, fun {lam} hlam => ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hrisk hlam
  linarith [show (p.z t₁ - p.z t₂) / m.zDotMax +
      lam * (rBar * (p.z t₁ - p.z t₂) / m.zDotMax) =
      (1 + lam * rBar) * (p.z t₁ - p.z t₂) / m.zDotMax by ring]

private lemma sum_depth_drop_le {G : Type*} {m : DecompressionModel G} (p : DepthTrajectory m 0) :
    ∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ j, a j ∈ Set.Icc 0 p.horizon) → (∀ j, b j ∈ Set.Icc 0 p.horizon) →
      (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
      ∀ {U : ℝ}, U ∈ Set.Icc 0 p.horizon → (∀ j, b j ≤ U) →
      ∑ j : Fin k, (p.z (a j) - p.z (b j)) ≤ p.z 0 - p.z U := by
  intro k; induction k with
  | zero =>
    intro _ _ _ _ _ _ U hU _
    simpa using p.z_antitoneOn (Set.left_mem_Icc.mpr p.hhorizon) hU hU.1
  | succ k ih =>
    intro a b ha hb hab hord U hU hbU; rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j => a j.castSucc) (fun j => b j.castSucc) (fun j => ha j.castSucc)
      (fun j => hb j.castSucc) (fun j => hab j.castSucc)
      (fun j₁ j₂ h => hord j₁.castSucc j₂.castSucc h) (ha (Fin.last k))
      fun j => hord j.castSucc (Fin.last k) (Fin.castSucc_lt_last j)
    linarith [sub_nonneg.mpr (p.z_antitoneOn (hb (Fin.last k)) hU (hbU (Fin.last k)))]

/-- Total max-rate transit risk and scalarized cost bounds (`lem:transit`). -/
theorem transitRunningRisk_total_bound {G : Type*} (m : DecompressionModel G)
    (p : DepthTrajectory m 0) (P : ℝ → EuclideanSpace ℝ (Fin m.n)) {rBar : ℝ} (hrBar : 0 ≤ rBar) :
    (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc 0 p.horizon →
      (∀ᵐ t ∂volume.restrict E, deriv p.z t = -m.zDotMax) →
      IntegrableOn (fun t => m.runningPenalty (p.z t) (P t)) E →
      (∀ t ∈ E, m.runningPenalty (p.z t) (P t) ≤ rBar) →
      (volume E).toReal ≤ m.zMax / m.zDotMax ∧
      ∫ t in E, m.runningPenalty (p.z t) (P t) ≤ rBar * m.zMax / m.zDotMax ∧
      (∀ {lam : ℝ}, 0 ≤ lam →
        (volume E).toReal + lam * ∫ t in E, m.runningPenalty (p.z t) (P t) ≤
          (1 + lam * rBar) * m.zMax / m.zDotMax)) ∧
    (∀ (k : ℕ) (a b : Fin k → ℝ),
      (∀ j, a j ∈ Set.Icc 0 p.horizon) → (∀ j, b j ∈ Set.Icc 0 p.horizon) →
      (∀ j, a j ≤ b j) → (∀ j₁ j₂ : Fin k, j₁ < j₂ → b j₁ ≤ a j₂) →
      (∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc (a j) (b j)), deriv p.z t = -m.zDotMax) →
      (∀ j, IntervalIntegrable (fun t => m.runningPenalty (p.z t) (P t)) volume (a j) (b j)) →
      (∀ j, ∀ t ∈ Set.Icc (a j) (b j), m.runningPenalty (p.z t) (P t) ≤ rBar) →
      ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax ∧
      ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (p.z t) (P t) ≤ rBar * m.zMax / m.zDotMax ∧
      (∀ {lam : ℝ}, 0 ≤ lam →
        ∑ j : Fin k, ((b j - a j) + lam * ∫ t in a j..b j, m.runningPenalty (p.z t) (P t)) ≤
          (1 + lam * rBar) * m.zMax / m.zDotMax)) := by
  refine ⟨fun E hE_meas hE_sub hE_drv hE_int hE_r => ?_,
    fun k a b ha hb hab hord hmax hint hr => ?_⟩
  · have hdr_full : ∫ s in (0 : ℝ)..p.horizon, -deriv p.z s = m.zStart := by
      rw [intervalIntegral.integral_neg, p.hz_ac.integral_eq_sub_of_ae_hasDerivAt (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_rate] with s hs hm
        exact (hs (Set.uIcc_of_le p.hhorizon ▸ Set.uIoc_subset_uIcc hm)).1), p.hz_end, p.hz_start]
      ring
    have hdr_int : IntegrableOn (fun s => -deriv p.z s) (Set.Icc 0 p.horizon) :=
      MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := m.zDotMax))
        ((measurable_deriv p.z).neg.aestronglyMeasurable.mono_measure le_rfl)
        (p.hz_rate.mono fun s hs => by
          rw [Real.norm_eq_abs, abs_neg, abs_le]; exact ⟨hs.2.1, hs.2.2.trans m.hzDotMax.le⟩)
    have hE_le := integral_mono_measure (Measure.restrict_mono hE_sub le_rfl)
      (p.hz_rate.mono fun s hs => neg_nonneg.mpr hs.2.2) hdr_int
    have hIcc_eq : ∫ s in Set.Icc 0 p.horizon, (-deriv p.z s) = m.zStart := by
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le p.hhorizon]
    have hE_eq : ∫ s in E, (-deriv p.z s) = (volume E).toReal * m.zDotMax := by
      rw [setIntegral_congr_ae hE_meas
          ((ae_restrict_iff' hE_meas).mp hE_drv |>.mono fun s hs hm => by rw [hs hm, neg_neg]),
        setIntegral_const, smul_eq_mul]; rfl
    have htime : (volume E).toReal ≤ m.zMax / m.zDotMax := by
      rw [le_div_iff₀ m.hzDotMax]; linarith [m.hzStart.2]
    have hvol_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hE_sub)
    have hrisk : ∫ t in E, m.runningPenalty (p.z t) (P t) ≤ rBar * m.zMax / m.zDotMax := by
      have h1 := setIntegral_mono_on hE_int (integrableOn_const (hs := hvol_fin) (C := rBar))
        hE_meas hE_r
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right htime hrBar).trans_eq (by ring))
    refine ⟨htime, hrisk, fun {lam} hlam => ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hrisk hlam,
      show m.zMax / m.zDotMax + lam * (rBar * m.zMax / m.zDotMax) =
        (1 + lam * rBar) * m.zMax / m.zDotMax by ring]
  · have hedge := fun j => transitRunningRisk_edge_bound m p P (ha j) (hb j) (hab j)
      (hmax j) (hint j) (hr j)
    have hdrop_sum : ∑ j : Fin k, (p.z (a j) - p.z (b j)) ≤ m.zStart := by
      have hle := sum_depth_drop_le p k a b ha hb hab hord (Set.right_mem_Icc.mpr p.hhorizon)
        fun j => (hb j).2
      linarith [p.hz_start, p.hz_end]
    have htime : ∑ j : Fin k, (b j - a j) ≤ m.zMax / m.zDotMax := by
      rw [Finset.sum_congr rfl fun j _ => (hedge j).1, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hdrop_sum.trans m.hzStart.2) m.hzDotMax.le
    have hrisk : ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (p.z t) (P t) ≤
        rBar * m.zMax / m.zDotMax := by
      have h1 : ∑ j : Fin k, ∫ t in a j..b j, m.runningPenalty (p.z t) (P t) ≤
          (rBar * ∑ j : Fin k, (p.z (a j) - p.z (b j))) / m.zDotMax := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_le_sum fun j _ => (hedge j).2.1
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdrop_sum.trans m.hzStart.2) hrBar) m.hzDotMax.le)
    refine ⟨htime, hrisk, fun {lam} hlam => ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hrisk hlam,
      show m.zMax / m.zDotMax + lam * (rBar * m.zMax / m.zDotMax) =
        (1 + lam * rBar) * m.zMax / m.zDotMax by ring]

end TransitRiskBounds

end Papers.arxiv_2510_17551
end
