module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2508_05863.CutSelection
public import Papers.arxiv_2508_05863.Decomposition
public import Papers.arxiv_2508_05863.MonotoneCuts

import PaperLib.Optimization.Benders.IntegerLShaped
import PaperLib.Optimization.Benders.PolyhedralDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic-Based Benders Decomposition Algorithm (Algorithm 1)

Formalizes Section 4.2.5 (`main_revision_arxiv.tex:605-644`, Algorithm 1) of Legault, Cabral,
and Sun (`arXiv:2508.05863v3`) under standard Lean axioms, building on the monotone cuts in
`MonotoneCuts.lean`:

- **Single-route unified cuts and LP Farkas separation**: validity of single-route unified Benders
  cuts for Eqs. `(8)–(9)` (`main_revision_arxiv.tex:459-471`; closest-cut separation
  `main_revision_arxiv.tex:577-578, 624`; `bfep_singleRoute_unified_cut_valid`) and Farkas
  feasibility ray extraction when the operational LP relaxation is infeasible
  (`exists_farkas_unifiedCut_of_lp_infeasible`).
- **Cut-pool master formulation (Algorithm 1, `main_revision_arxiv.tex:615`)**: `BendersCutPool`
  (with monotone optimality cuts `(7b)`, monotone feasibility cuts `(18)–(20)`, and master problem
  strengthening Eqs. `(10)–(15)` at `main_revision_arxiv.tex:484-541`), `IsSound`,
  `IsMasterPoolFeasible`, `IsApproxMasterPoolFeasible`, and validity at every operationally
  feasible plan.
- **Anytime bounds, `ε`-optimality, and finite convergence (Algorithm 1,
  `main_revision_arxiv.tex:608, 616-641`)**: global bounds `benders_anytime_bounds` (covering
  both exact master solves and early stopping), gap certificate `benders_eps_optimal_of_gap_le`,
  and exact finite termination `benders_finite_termination` via
  `Optimization.cuttingPlane_finite_termination`.

## Main declarations

- `BFEPInstance.bfep_singleRoute_unified_cut_valid`,
  `BFEPInstance.exists_farkas_unifiedCut_of_lp_infeasible`.
- `BFEPInstance.BendersCutPool`, `BFEPInstance.BendersCutPool.Subset`,
  `BFEPInstance.BendersCutPool.IsSound`, `BFEPInstance.emptyBendersCutPool`,
  `BFEPInstance.IsMasterPoolFeasible`, `BFEPInstance.IsApproxMasterPoolFeasible`,
  `BFEPInstance.masterPoolFeasible_of_operationalFeasible`,
  `BFEPInstance.approxMasterPoolFeasible_of_operationalFeasible`.
- `BFEPInstance.BendersIterate`, `BFEPInstance.benders_anytime_bounds`,
  `BFEPInstance.benders_eps_optimal_of_gap_le`, `BFEPInstance.benders_finite_termination`.

## Source correspondence

- `main_revision_arxiv.tex:605-644` (Sec. 4.2.5, Algorithm 1): Algorithm 1 soundness, anytime bounds
  and early stopping (`main_revision_arxiv.tex:608, 616-641`), and finite convergence.
- `main_revision_arxiv.tex:459-471, 577-578, 624`: single-route subproblem Eqs. `(8)–(9)` and
  closest-cut separation;
  `main_revision_arxiv.tex:484-541`: master problem strengthening Eqs. `(10)–(15)`.
- See `MonotoneCuts.lean` for monotone optimality cut `(7b)` (`main_revision_arxiv.tex:431`),
  strengthened monotone feasibility cuts `(18)–(20)` (`main_revision_arxiv.tex:581-603`, including
  the `(inst.terminalsOf r).Nonempty` guard on `(18)`), and sparse indicator pool encoding
  (`main_revision_arxiv.tex:1088-1090`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

private lemma ereal_coe_sum_alg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

namespace BFEPInstance

section BendersAlgorithm

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Validity of unified Benders cuts for the single-route LP operational subproblems
`(8)–(9)` (`main_revision_arxiv.tex:459-471`;
closest-cut separation `main_revision_arxiv.tex:577-578, 624`). -/
theorem bfep_singleRoute_unified_cut_valid (p : Fin inst.numPeriods) (r : R)
    (xp : StrategicState R B I J K) {θ : ℝ}
    {q : (OpSingleRouteRow B I J K inst.batteryCap inst.numIntervals → ℝ) × ℝ}
    (hq : q ∈ UnifiedDualCone (inst.singleRouteNegMat r) (inst.singleRouteCostVec p r))
    (hθ : inst.singleRouteLPValue p xp r ≤ (θ : EReal)) :
    (inst.singleRouteNegRHS p xp r) ⬝ᵥ q.1 ≤ q.2 * θ := by
  have hsub : bendersSubVal (inst.singleRouteNegMat r)
      (0 : Matrix (OpSingleRouteRow B I J K inst.batteryCap inst.numIntervals) Empty ℝ)
      (inst.singleRouteNegRHS p xp r) (inst.singleRouteCostVec p r) 0 =
      inst.singleRouteLPValue p xp r := by
    rw [bendersSubVal_def, singleRouteLPValue_def]
    congr 1; ext z
    constructor
    · rintro ⟨vec, hvec, rfl⟩
      let y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ :=
        { w := fun r' b s t ↦ if r' = r then vec (.w b s t) else 0
          v := fun r' b s t ↦ if r' = r then vec (.v b s t) else 0
          z := fun r' b i k s t ↦ if r' = r then vec (.z b i k s t) else 0
          wTilde := fun r' j t ↦ if r' = r then vec (.wTilde j t) else 0
          wHat := fun r' t ↦ if r' = r then vec (.wHat t) else 0 }
      have hvec' : y.routeVec inst r = vec := by
        ext idx; cases idx <;> simp [y]
      refine ⟨y, (inst.isSingleRouteLPFeasible_iff_compact p xp r y).mpr ?_, ?_⟩
      · simpa [hvec'] using hvec
      · simp [singleRouteCost_apply, hvec']
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.routeVec inst r, ?_, ?_⟩
      · simpa using (inst.isSingleRouteLPFeasible_iff_compact p xp r y).mp hy
      · simp [singleRouteCost_apply]
  have hle : bendersSubVal (inst.singleRouteNegMat r)
      (0 : Matrix (OpSingleRouteRow B I J K inst.batteryCap inst.numIntervals) Empty ℝ)
      (inst.singleRouteNegRHS p xp r) (inst.singleRouteCostVec p r) 0 ≤ (θ : EReal) :=
    hsub.symm ▸ hθ
  have hcut := unifiedCut_sound_of_bendersSubVal_le hq hle
  rw [satisfiesUnifiedCut_iff, unifiedCutVal_def, Matrix.zero_mulVec, sub_zero] at hcut
  linarith

/-- If the operational LP relaxation at `xp` in period `p` is infeasible, Farkas duality
produces a unified feasibility ray `(σ, 0) ∈ UnifiedDualCone` strictly separating `xp` from
the LP-feasible domain regardless of `Θ`. -/
theorem exists_farkas_unifiedCut_of_lp_infeasible (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K)
    (hinfeas : ¬ ∃ y, inst.IsOperationalLPFeasible p xp y) :
    ∃ σ : OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ,
      (σ, (0 : ℝ)) ∈ UnifiedDualCone inst.compactNegMat (inst.compactCostVec p) ∧
      ∀ θ : ℝ, ¬ SatisfiesUnifiedCut inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
        (σ, 0) xp.toRealVec θ := by
  have hno : ¬ ∃ vec, LinearProgramming.IsIneqPrimalFeasible inst.compactNegMat
      (inst.compactNegRHS p xp) vec := fun ⟨vec, hvec⟩ ↦
    hinfeas ⟨operationalVarsOfTotalVec inst vec,
      (inst.isOperationalLPFeasible_iff_compact p xp _).mpr (by simpa using hvec)⟩
  have hex : ∃ σ ∈ Optimization.farkasRecessionCone inst.compactNegMat,
      0 < inst.compactNegRHS p xp ⬝ᵥ σ := by
    by_contra hall; push Not at hall
    exact hno ((Optimization.exists_isIneqPrimalFeasible_iff_farkasRecessionCone
      inst.compactNegMat (inst.compactNegRHS p xp)).mpr hall)
  obtain ⟨σ, hσ, hpos⟩ := hex
  have hcone : (σ, (0 : ℝ)) ∈ UnifiedDualCone inst.compactNegMat (inst.compactCostVec p) :=
    (unifiedCut_eq_stdFeasCut_of_zero (B := inst.bfepOpStratMat) (b := inst.bfepOpBaseRHS p)
      (x := xp.toRealVec) (θ := 0) rfl).1.mpr hσ
  refine ⟨σ, hcone, fun θ hsat ↦ ?_⟩
  rw [satisfiesUnifiedCut_iff, unifiedCutVal_def, zero_mul, sub_zero,
    ← inst.compactNegRHS_eq_sub_mulVec p xp] at hsat
  linarith

/-- Cut pool maintained by Algorithm 1 (`main_revision_arxiv.tex:605-644`),
storing multi-route unified LP cuts, single-route unified LP cuts `(8)–(9)`, monotone optimality
cuts `(7b)` (`main_revision_arxiv.tex:431`), and monotone feasibility
cuts `(18)–(20)` (`main_revision_arxiv.tex:581-603`). -/
structure BendersCutPool where
  /-- Multi-route unified LP dual cuts `(π, π₀) ∈ Π^0_p` (Eq. `(17)`,
  Algorithm 1, `main_revision_arxiv.tex:622`). -/
  lpMultiCuts : Fin inst.numPeriods →
    Set ((OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ) × ℝ)
  /-- Single-route unified LP dual cuts `(π, π₀)` for each route `r`
  (Model `(8)`, `main_revision_arxiv.tex:459-471, 577-578, 624`). -/
  lpSingleCuts : Fin inst.numPeriods → R →
    Set ((OpSingleRouteRow B I J K inst.batteryCap inst.numIntervals → ℝ) × ℝ)
  /-- Monotone integer optimality cut anchor points `x'_p ∈ S(Q_p)` (`(7b)`,
  `main_revision_arxiv.tex:431`, Algorithm 1 at `main_revision_arxiv.tex:632`). -/
  optCuts : Fin inst.numPeriods → Set (StrategicState R B I J K)
  /-- Single-route monotone feasibility cuts `(r, x'_p)` (`(18)`,
  `main_revision_arxiv.tex:587-589, 634`). -/
  feasCutsSR : Fin inst.numPeriods → Set (R × StrategicState R B I J K)
  /-- Multi-route aggregate-depot feasibility cuts `(x'_p, chiLB)` (`(19)`,
  `main_revision_arxiv.tex:593-595, 634`). -/
  feasCutsMR : Fin inst.numPeriods → Set (StrategicState R B I J K × ℕ)
  /-- Generic monotone feasibility cuts `x'_p ∉ S(Q_p)` (`(20)`,
  `main_revision_arxiv.tex:599-601, 634`). -/
  feasCutsGen : Fin inst.numPeriods → Set (StrategicState R B I J K)

/-- Componentwise cut-pool inclusion `p₁ ⊆ p₂` across all six cut families in Algorithm 1. -/
def BendersCutPool.Subset (p₁ p₂ : inst.BendersCutPool) : Prop :=
  (∀ p, p₁.lpMultiCuts p ⊆ p₂.lpMultiCuts p) ∧
  (∀ p r, p₁.lpSingleCuts p r ⊆ p₂.lpSingleCuts p r) ∧
  (∀ p, p₁.optCuts p ⊆ p₂.optCuts p) ∧
  (∀ p, p₁.feasCutsSR p ⊆ p₂.feasCutsSR p) ∧
  (∀ p, p₁.feasCutsMR p ⊆ p₂.feasCutsMR p) ∧
  (∀ p, p₁.feasCutsGen p ⊆ p₂.feasCutsGen p)

/-- Soundness invariant on a Benders cut pool: every stored cut holds at all operationally
feasible strategic states (requiring `(inst.terminalsOf r).Nonempty` for single-route cut `(18)`,
see `MonotoneCuts.lean`). -/
def BendersCutPool.IsSound (pool : inst.BendersCutPool) : Prop :=
  (∀ p q, q ∈ pool.lpMultiCuts p →
    q ∈ UnifiedDualCone inst.compactNegMat (inst.compactCostVec p)) ∧
  (∀ p r q, q ∈ pool.lpSingleCuts p r →
    q ∈ UnifiedDualCone (inst.singleRouteNegMat r) (inst.singleRouteCostVec p r)) ∧
  (∀ p x'p, x'p ∈ pool.optCuts p → x'p ∈ inst.periodSupport p) ∧
  (∀ p r x'p, (r, x'p) ∈ pool.feasCutsSR p →
    (inst.terminalsOf r).Nonempty ∧ ¬ ∃ y, inst.IsFleetAssignmentFeasible p r x'p y) ∧
  (∀ p x'p chiLB, (x'p, chiLB) ∈ pool.feasCutsMR p →
    ∀ xp, (∃ y, inst.IsOperationalFeasible p xp y) → feasCutMR x'p chiLB xp) ∧
  (∀ p x'p, x'p ∈ pool.feasCutsGen p → x'p ∉ inst.periodSupport p)

/-- Empty initial cut pool (trivially sound). -/
def emptyBendersCutPool : inst.BendersCutPool where
  lpMultiCuts _ := ∅
  lpSingleCuts _ _ := ∅
  optCuts _ := ∅
  feasCutsSR _ := ∅
  feasCutsMR _ := ∅
  feasCutsGen _ := ∅

lemma emptyBendersCutPool_isSound : inst.emptyBendersCutPool.IsSound :=
  ⟨fun _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
   fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩

/-- Feasibility of `(x, Θ, θ)` in the disaggregated relaxed master problem `MP`
(Algorithm 1, `main_revision_arxiv.tex:615`, Eqs. `(8)–(9)` at
`main_revision_arxiv.tex:459-471`). -/
def IsMasterPoolFeasible (pool : inst.BendersCutPool)
    (x : StrategicPlan R B I J K inst.numPeriods)
    (Θ : Fin inst.numPeriods → ℝ) (θ : Fin inst.numPeriods → R → ℝ) : Prop :=
  inst.IsStrategicFeasible x ∧
  (∀ p : Fin inst.numPeriods, 0 ≤ Θ p) ∧
  (∀ p : Fin inst.numPeriods, ∀ r : R, 0 ≤ θ p r) ∧
  (∀ p : Fin inst.numPeriods, Θ p = ∑ r : R, θ p r) ∧
  (∀ p : Fin inst.numPeriods, ∀ q ∈ pool.lpMultiCuts p,
    SatisfiesUnifiedCut inst.bfepOpStratMat (inst.bfepOpBaseRHS p) q (x p).toRealVec (Θ p)) ∧
  (∀ p : Fin inst.numPeriods, ∀ r : R, ∀ q ∈ pool.lpSingleCuts p r,
    (inst.singleRouteNegRHS p (x p) r) ⬝ᵥ q.1 ≤ q.2 * θ p r) ∧
  (∀ p : Fin inst.numPeriods, ∀ x'p ∈ pool.optCuts p,
    inst.monotoneOptCut p x'p (x p) ≤ (Θ p : EReal)) ∧
  (∀ p : Fin inst.numPeriods, ∀ r x'p, (r, x'p) ∈ pool.feasCutsSR p →
    feasCutSR r x'p (x p)) ∧
  (∀ p : Fin inst.numPeriods, ∀ x'p chiLB, (x'p, chiLB) ∈ pool.feasCutsMR p →
    feasCutMR x'p chiLB (x p)) ∧
  (∀ p : Fin inst.numPeriods, ∀ x'p ∈ pool.feasCutsGen p, feasCutGen x'p (x p))

/-- Relaxed master problem `MP` augmented with the compact approximate operational model
Eqs. `(10)–(15)` (`main_revision_arxiv.tex:484-541`, Algorithm 1 at
`main_revision_arxiv.tex:615`). -/
def IsApproxMasterPoolFeasible
    (pool : inst.BendersCutPool) (x : StrategicPlan R B I J K inst.numPeriods)
    (Θ : Fin inst.numPeriods → ℝ) (θ : Fin inst.numPeriods → R → ℝ) : Prop :=
  inst.IsMasterPoolFeasible pool x Θ θ ∧
  ∀ p : Fin inst.numPeriods, ∃ ω : ApproxServiceVars R B,
    inst.IsApproxOperationalFeasible p (x p) ω ∧
    ∀ r : R, inst.approxRouteCost p r ω ≤ θ p r

lemma isApproxMasterPoolFeasible_toMaster
    {pool : inst.BendersCutPool} {x : StrategicPlan R B I J K inst.numPeriods}
    {Θ : Fin inst.numPeriods → ℝ} {θ : Fin inst.numPeriods → R → ℝ}
    (h : inst.IsApproxMasterPoolFeasible pool x Θ θ) :
    inst.IsMasterPoolFeasible pool x Θ θ := h.1

lemma masterPoolFeasible_of_operationalFeasible {pool : inst.BendersCutPool}
    (hsound : pool.IsSound) {x : StrategicPlan R B I J K inst.numPeriods}
    (hx : inst.IsStrategicFeasible x)
    (y : Fin inst.numPeriods →
      OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ)
    (hy : ∀ p : Fin inst.numPeriods, inst.IsOperationalFeasible p (x p) (y p)) :
    inst.IsMasterPoolFeasible pool x
      (fun p ↦ inst.operationalCost p (y p).toReal)
      (fun p r ↦ inst.singleRouteCost p r (y p).toReal) := by
  refine ⟨hx, fun p ↦ inst.operationalCost_nonneg p ((inst.isOperationalLPFeasible_iff).mp
      (hy p).toLP).1,
    fun p r ↦ inst.singleRouteCost_nonneg p r fun idx ↦ by
      have hnn := (operationalVars_nonneg_iff (inst := inst)).mp
        (operationalVars_nonneg_toReal inst (y p))
      cases idx with
      | w b s t => rw [OperationalVars.routeVec_w]; exact hnn.1 r b s t
      | v b s t => rw [OperationalVars.routeVec_v]; exact hnn.2.1 r b s t
      | z b i k s t => rw [OperationalVars.routeVec_z]; exact hnn.2.2.1 r b i k s t
      | wTilde j t => rw [OperationalVars.routeVec_wTilde]; exact hnn.2.2.2.1 r j t
      | wHat t => rw [OperationalVars.routeVec_wHat]; exact hnn.2.2.2.2 r t,
    fun p ↦ (inst.sum_singleRouteCost_eq_operationalCost p (y p).toReal).symm,
    fun p q hq ↦ inst.bfep_unified_cut_valid p (x p) (hsound.1 p q hq)
      (inst.operationalLPValue_le_cost (hy p).toLP),
    fun p r q hq ↦ inst.bfep_singleRoute_unified_cut_valid p r (x p) (hsound.2.1 p r q hq)
      ((inst.singleRouteLPValue_le_singleRouteValue p (x p) r).trans
        (by rw [singleRouteValue_def]; exact sInf_le ⟨y p, (hy p).toSingleRoute r, rfl⟩)),
    fun p x'p _ ↦ (inst.monotoneOptCut_sound p x'p (x p)).trans
      (inst.operationalValue_le_cost (hy p)),
    fun p r x'p hsr ↦ inst.feasCutSR_sound (hsound.2.2.2.1 p r x'p hsr).1
      (hsound.2.2.2.1 p r x'p hsr).2 ⟨y p, hy p⟩,
    fun p x'p chiLB hmr ↦ hsound.2.2.2.2.1 p x'p chiLB hmr (x p) ⟨y p, hy p⟩,
    fun p x'p hgen ↦ inst.feasCutGen_sound (hsound.2.2.2.2.2 p x'p hgen) ⟨y p, hy p⟩⟩

lemma approxMasterPoolFeasible_of_operationalFeasible
    {pool : inst.BendersCutPool} (hsound : pool.IsSound)
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x)
    (y : Fin inst.numPeriods →
      OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ)
    (hy : ∀ p : Fin inst.numPeriods, inst.IsOperationalFeasible p (x p) (y p)) :
    inst.IsApproxMasterPoolFeasible pool x
      (fun p ↦ inst.operationalCost p (y p).toReal)
      (fun p r ↦ inst.singleRouteCost p r (y p).toReal) := by
  refine ⟨inst.masterPoolFeasible_of_operationalFeasible hsound hx y hy, fun p ↦ ?_⟩
  obtain ⟨ω, hω, _, hrc, _⟩ :=
    inst.exists_approxOperationalFeasible_of_operationalLPFeasible (hy p).toLP
  exact ⟨ω, hω, hrc⟩

private lemma monotoneMasterObj_le_bfepTotalCost_of_lb {pool : inst.BendersCutPool}
    (hsound : pool.IsSound) {LB : ℝ}
    (hLB : ∀ x Θ θ, inst.IsMasterPoolFeasible pool x Θ θ → LB ≤ inst.monotoneMasterObj x Θ) :
    (LB : EReal) ≤ inst.bfepOptimalValue := by
  rw [bfepOptimalValue_def]
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases hsup : ∀ p : Fin inst.numPeriods, x p ∈ inst.periodSupport p
  · have hobj_eq :
        ((inst.monotoneMasterObj x (fun p ↦ (inst.operationalValue p (x p)).toReal) : ℝ) :
          EReal) = inst.bfepTotalCost x := by
      rw [monotoneMasterObj_apply, bfepTotalCost_def, ereal_coe_sum_alg]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add, EReal.coe_add, add_assoc,
        inst.coe_toReal_operationalValue (hsup p)]
    rw [← hobj_eq, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let wMax : ℝ := max 1 (∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1))
    have hwPos : 0 < wMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := ε / wMax
    have hδ : 0 < δ := div_pos hε hwPos
    have hyEx : ∀ p : Fin inst.numPeriods,
        ∃ y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ,
          inst.IsOperationalFeasible p (x p) y ∧
          inst.operationalCost p y.toReal <
            (inst.operationalValue p (x p)).toReal + δ := fun p ↦ by
      let q : ℝ := (inst.operationalValue p (x p)).toReal
      have hq : (q : EReal) = inst.operationalValue p (x p) :=
        inst.coe_toReal_operationalValue (hsup p)
      have hlt : inst.operationalValue p (x p) < ((q + δ : ℝ) : EReal) := by
        rw [← hq, EReal.coe_lt_coe_iff]; linarith
      rw [operationalValue_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ := hlt
      exact ⟨y, hy, EReal.coe_lt_coe_iff.mp hcy⟩
    choose y hy hyc using hyEx
    have hm := inst.masterPoolFeasible_of_operationalFeasible hsound hx y hy
    have hle := hLB x _ _ hm
    have hdiff : inst.monotoneMasterObj x (fun p ↦ inst.operationalCost p (y p).toReal) ≤
        inst.monotoneMasterObj x (fun p ↦ (inst.operationalValue p (x p)).toReal) + ε := by
      rw [monotoneMasterObj_apply, monotoneMasterObj_apply]
      have hsub :
          (∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1) *
            (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec +
              inst.operationalCost p (y p).toReal)) -
          (∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1) *
            (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec +
              (inst.operationalValue p (x p)).toReal)) ≤
          (∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1)) * δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hgp : 0 ≤ inst.discountFactor ^ (p.1 + 1) := pow_nonneg inst.discountFactor_pos.le _
        have h1 : inst.operationalCost p (y p).toReal -
            (inst.operationalValue p (x p)).toReal ≤ δ := by linarith [hyc p]
        calc
          inst.discountFactor ^ (p.1 + 1) *
              (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec +
                inst.operationalCost p (y p).toReal) -
            inst.discountFactor ^ (p.1 + 1) *
              (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec +
                (inst.operationalValue p (x p)).toReal)
            = inst.discountFactor ^ (p.1 + 1) *
                (inst.operationalCost p (y p).toReal - (inst.operationalValue p (x p)).toReal) := by
                ring
          _ ≤ inst.discountFactor ^ (p.1 + 1) * δ := mul_le_mul_of_nonneg_left h1 hgp
      have hsum_le : (∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1)) * δ ≤ ε := by
        calc (∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1)) * δ
            ≤ wMax * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
          _ = ε := mul_div_cancel₀ ε hwPos.ne'
      linarith
    linarith
  · push Not at hsup; obtain ⟨p₀, hp₀⟩ := hsup
    rw [mem_periodSupport_iff] at hp₀
    have htop : inst.operationalValue p₀ (x p₀) = ⊤ := top_le_iff.mp (not_lt.mp hp₀)
    have hnb : ∀ s : Finset (Fin inst.numPeriods),
        (∑ p ∈ s, ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
          ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p))) ≠ ⊥ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.sum_insert hp]
        refine EReal.add_ne_bot_iff.mpr ⟨fun hbot ↦ ?_, ih⟩
        have hle : ((inst.discountFactor ^ (p.1 + 1) *
            (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec) : ℝ) : EReal) ≤
            ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
              ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p)) := by
          rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add]
          refine mul_le_mul_of_nonneg_left ?_
            (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le _))
          rw [← add_assoc]; exact le_add_of_nonneg_right (inst.operationalValue_nonneg p (x p))
        rw [hbot] at hle; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    rw [bfepTotalCost_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
    have hterm0 : ((inst.discountFactor ^ (p₀.1 + 1) : ℝ) : EReal) *
        ((inst.periodInvestCost x p₀ : EReal) + inst.periodOperCost p₀ (x p₀)) = ⊤ := by
      rw [periodOperCost_def, htop, EReal.coe_add_top, EReal.coe_add_top,
        EReal.coe_mul_top_of_pos (pow_pos inst.discountFactor_pos (p₀.1 + 1))]
    rw [hterm0, EReal.top_add_of_ne_bot (hnb _)]
    exact le_top

/-- State of an iteration of Algorithm 1 (`main_revision_arxiv.tex:616-641`). -/
structure BendersIterate (inst : BFEPInstance R B I J K) where
  /-- Current active cut pool `pool^l`. -/
  pool : inst.BendersCutPool
  /-- Master strategic candidate `x'`. -/
  x : StrategicPlan R B I J K inst.numPeriods
  /-- Period operational recourse estimates `Θ'`. -/
  Theta : Fin inst.numPeriods → ℝ
  /-- Route-disaggregated operational estimates `θ'`. -/
  theta : Fin inst.numPeriods → R → ℝ
  /-- Global lower bound `LB` (from exact master solve or early-stopping `LB^R`,
  `main_revision_arxiv.tex:608, 617-618`). -/
  lb : ℝ
  /-- Current incumbent upper bound `UB` (`⊤` before the first feasible incumbent). -/
  ub : EReal

/-- Anytime validity of bounds `(LB, UB)` produced by Algorithm 1 (`main_revision_arxiv.tex:608,
616-641`): both in the exact master case and under early stopping (`LB ≤ inf MP`,
`main_revision_arxiv.tex:608`), `LB ≤ bfepOptimalValue ≤ UB`, and incumbent updates preserve
`bfepOptimalValue ≤ UB`. -/
theorem benders_anytime_bounds {it : BendersIterate inst}
    (hsound : it.pool.IsSound)
    (hlb : ∀ x Θ θ, inst.IsMasterPoolFeasible it.pool x Θ θ →
      it.lb ≤ inst.monotoneMasterObj x Θ)
    (hub : inst.bfepOptimalValue ≤ it.ub) :
    (it.lb : EReal) ≤ inst.bfepOptimalValue ∧
    inst.bfepOptimalValue ≤ it.ub ∧
    (∀ xCand, inst.IsStrategicFeasible xCand →
      (∀ p, xCand p ∈ inst.periodSupport p) →
      ∀ ubPrev : ℝ, inst.bfepOptimalValue ≤ (ubPrev : EReal) →
        let candCost := inst.monotoneMasterObj xCand
          (fun p ↦ (inst.operationalValue p (xCand p)).toReal)
        inst.bfepOptimalValue ≤
          ((PaperLib.Optimization.bendersUpperBoundUpdate ubPrev candCost : ℝ) : EReal)) := by
  refine ⟨inst.monotoneMasterObj_le_bfepTotalCost_of_lb hsound hlb, hub, ?_⟩
  intro xCand hxCand hsup ubPrev hubPrev candCost
  have hcand_eq : (candCost : EReal) = inst.bfepTotalCost xCand := by
    dsimp only [candCost]
    rw [monotoneMasterObj_apply, bfepTotalCost_def, ereal_coe_sum_alg]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add, EReal.coe_add, add_assoc,
      inst.coe_toReal_operationalValue (hsup p)]
  have hopt_le : inst.bfepOptimalValue ≤ (candCost : EReal) := by
    rw [hcand_eq, bfepOptimalValue_def]
    exact sInf_le ⟨xCand, hxCand, rfl⟩
  rw [PaperLib.Optimization.bendersUpperBoundUpdate_apply]
  rcases min_cases ubPrev candCost with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [hm, hubPrev, hopt_le]

/-- `ε`-optimality certificate upon Algorithm 1 termination when `relativeOptimalityGap ub lb ≤ ε`
(Algorithm 1, `main_revision_arxiv.tex:616`, via
`PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le`). -/
theorem benders_eps_optimal_of_gap_le {ub lb zStar ε : ℝ}
    (hopt : inst.bfepOptimalValue = (zStar : EReal))
    (hubPos : 0 < ub) (hlb : (lb : EReal) ≤ inst.bfepOptimalValue)
    (hub : inst.bfepOptimalValue ≤ (ub : EReal))
    (hgap : Optimization.relativeOptimalityGap ub lb ≤ ε) :
    (1 - ε) * ub ≤ zStar ∧ ub - zStar ≤ ε * ub ∧ 0 ≤ ub - zStar := by
  rw [hopt, EReal.coe_le_coe_iff] at hlb hub
  exact PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le hubPos hlb hub hgap

/-- Finite termination and exact global optimality of Algorithm 1
(`main_revision_arxiv.tex:605-644`) over any finite strategically feasible set
`{x | inst.IsStrategicFeasible x}.Finite`, proved directly via
`Optimization.cuttingPlane_finite_termination`: every non-terminated step generates either a
Farkas LP feasibility cut or monotone feasibility cut `(18)–(20)`
(`main_revision_arxiv.tex:581-603`) permanently excluding `x t`, or a monotone optimality cut `(7b)`
(`main_revision_arxiv.tex:431`) tightening `Θ` on at least one period `p`. -/
theorem benders_finite_termination
    (hXFin : {x : StrategicPlan R B I J K inst.numPeriods | inst.IsStrategicFeasible x}.Finite)
    (pool : ℕ → inst.BendersCutPool)
    (x : ℕ → StrategicPlan R B I J K inst.numPeriods)
    (Theta : ℕ → Fin inst.numPeriods → ℝ)
    (theta : ℕ → Fin inst.numPeriods → R → ℝ)
    (hFeas : ∀ t, inst.IsMasterPoolFeasible (pool t) (x t) (Theta t) (theta t))
    (hSound : ∀ t, (pool t).IsSound)
    (hMin : ∀ t x' Θ' θ', inst.IsMasterPoolFeasible (pool t) x' Θ' θ' →
      inst.monotoneMasterObj (x t) (Theta t) ≤ inst.monotoneMasterObj x' Θ')
    (hPoolMono : ∀ s t, s < t → BendersCutPool.Subset inst (pool s) (pool t))
    (hCutInfeas : ∀ s, (∃ p, x s p ∉ inst.periodSupport p) →
      ∃ p,
        (∃ σ, (σ, (0 : ℝ)) ∈ (pool (s + 1)).lpMultiCuts p ∧
          ¬ SatisfiesUnifiedCut inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
              (σ, 0) (x s p).toRealVec 0) ∨
        (∃ r σ, (σ, (0 : ℝ)) ∈ (pool (s + 1)).lpSingleCuts p r ∧
          0 < (inst.singleRouteNegRHS p (x s p) r) ⬝ᵥ σ) ∨
        (∃ r, (r, x s p) ∈ (pool (s + 1)).feasCutsSR p) ∨
        (∃ chiLB, (x s p, chiLB) ∈ (pool (s + 1)).feasCutsMR p ∧
          ∑ i : I, ∑ k : K, (x s p).depotCharger i k < chiLB) ∨
        x s p ∈ (pool (s + 1)).feasCutsGen p)
    (hCutOpt : ∀ s, (∀ p, x s p ∈ inst.periodSupport p) →
      ∀ p, Theta s p < (inst.operationalValue p (x s p)).toReal →
        x s p ∈ (pool (s + 1)).optCuts p) :
    let done : ℕ → Prop := fun t ↦ ∀ p : Fin inst.numPeriods,
      x t p ∈ inst.periodSupport p ∧ (inst.operationalValue p (x t p)).toReal ≤ Theta t p
    let C : Set (StrategicPlan R B I J K inst.numPeriods ⊕
        (Fin inst.numPeriods × StrategicState R B I J K)) :=
      (Sum.inl '' {x' | inst.IsStrategicFeasible x'}) ∪
        (Sum.inr '' (Set.univ ×ˢ ⋃ x' ∈ {x' | inst.IsStrategicFeasible x'}, Set.range x'))
    C.Finite ∧
      {t : ℕ | ¬ done t}.Finite ∧
      {t : ℕ | ¬ done t}.ncard ≤ C.ncard ∧
      ∃ T ≤ C.ncard, done T ∧
        (inst.monotoneMasterObj (x T) (Theta T) : EReal) = inst.bfepTotalCost (x T) ∧
        inst.bfepTotalCost (x T) = inst.bfepOptimalValue := by
  classical
  intro done C
  let X_feas : Set (StrategicPlan R B I J K inst.numPeriods) :=
    {x' | inst.IsStrategicFeasible x'}
  have hUnionFin : (⋃ x' ∈ X_feas, Set.range x').Finite :=
    hXFin.biUnion fun x' _ ↦ Set.finite_range x'
  have hC : C.Finite :=
    (hXFin.image Sum.inl).union
      (((Set.finite_univ : (Set.univ : Set (Fin inst.numPeriods)).Finite).prod
        hUnionFin).image Sum.inr)
  let eval : (StrategicPlan R B I J K inst.numPeriods ⊕
      (Fin inst.numPeriods × StrategicState R B I J K)) →
      (StrategicPlan R B I J K inst.numPeriods × (Fin inst.numPeriods → ℝ)) → ℝ := fun
    | .inl x' => fun pt ↦ if pt.1 = x' then 1 else 0
    | .inr (p, xp') => fun pt ↦
        if pt.1 p = xp' then (inst.operationalValue p xp').toReal - pt.2 p else 0
  let c : ℕ → (StrategicPlan R B I J K inst.numPeriods ⊕
      (Fin inst.numPeriods × StrategicState R B I J K)) := fun t ↦
    if h : (∀ p, x t p ∈ inst.periodSupport p) ∧
        (∃ p, Theta t p < (inst.operationalValue p (x t p)).toReal)
    then let p := Classical.choose h.2; .inr (p, x t p)
    else .inl (x t)
  have hPoolTrans : ∀ s t, s < t → BendersCutPool.Subset inst (pool (s + 1)) (pool t) :=
    fun s t hst ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hst) with rfl | hlt
      · exact ⟨fun _ ↦ Set.Subset.rfl, fun _ _ ↦ Set.Subset.rfl, fun _ ↦ Set.Subset.rfl,
          fun _ ↦ Set.Subset.rfl, fun _ ↦ Set.Subset.rfl, fun _ ↦ Set.Subset.rfl⟩
      · exact hPoolMono (s + 1) t hlt
  have hCut : ∀ s t, s < t → ¬ done s → eval (c s) (x t, Theta t) ≤ 0 := fun s t hst hns ↦ by
    dsimp only [c]
    split_ifs with h
    · set p := Classical.choose h.2
      dsimp only [eval]
      split_ifs with heq
      · have hmem : x s p ∈ (pool t).optCuts p :=
          (hPoolTrans s t hst).2.2.1 p (hCutOpt s h.1 p (Classical.choose_spec h.2))
        have hcut := (hFeas t).2.2.2.2.2.2.1 p (x s p) hmem
        rw [heq, inst.monotoneOptCut_exact p (x s p),
          ← inst.coe_toReal_operationalValue (h.1 p), EReal.coe_le_coe_iff] at hcut
        linarith
      · exact le_rfl
    · have hin : ∃ p, x s p ∉ inst.periodSupport p := by
        by_contra hno; push Not at hno
        have hex : ∃ p, Theta s p < (inst.operationalValue p (x s p)).toReal := by
          by_contra hle; push Not at hle
          exact hns fun p ↦ ⟨hno p, hle p⟩
        exact h ⟨hno, hex⟩
      have hne : x t ≠ x s := by
        intro heq
        obtain ⟨p, hcut⟩ := hCutInfeas s hin
        have hxp : x t p = x s p := congrArg (fun plan ↦ plan p) heq
        have hsub := hPoolTrans s t hst
        have hft := hFeas t
        rcases hcut with ⟨σ, hm, hviol⟩ | ⟨r, σ, hm, hpos⟩ | ⟨r, hm⟩ | ⟨chiLB, hm, hlt⟩ | hm
        · have hsat := hft.2.2.2.2.1 p (σ, 0) (hsub.1 p hm)
          rw [satisfiesUnifiedCut_iff, unifiedCutVal_def, zero_mul, sub_zero, hxp] at hsat
          apply hviol
          rw [satisfiesUnifiedCut_iff, unifiedCutVal_def, zero_mul, sub_zero]
          exact hsat
        · have hsat := hft.2.2.2.2.2.1 p r (σ, 0) (hsub.2.1 p r hm)
          rw [hxp] at hsat
          linarith
        · have hsr := hft.2.2.2.2.2.2.2.1 p r (x s p) (hsub.2.2.2.1 p hm)
          rw [hxp, feasCutSR_iff] at hsr
          exact hsr ⟨fun _ ↦ le_rfl, le_rfl⟩
        · have hmr := hft.2.2.2.2.2.2.2.2.1 p (x s p) chiLB (hsub.2.2.2.2.1 p hm)
          have hgen := feasCutMR_imp_feasCutGen hlt hmr
          rw [hxp, feasCutGen_iff] at hgen
          exact hgen le_rfl
        · have hgen := hft.2.2.2.2.2.2.2.2.2 p (x s p) (hsub.2.2.2.2.2 p hm)
          rw [hxp, feasCutGen_iff] at hgen
          exact hgen le_rfl
      dsimp only [eval]
      simp [hne]
  have hStep : ∀ t, ¬ done t → c t ∈ C ∧ 0 < eval (c t) (x t, Theta t) := fun t _hnd ↦ by
    dsimp only [c]
    split_ifs with h
    · set p := Classical.choose h.2
      refine ⟨Or.inr ⟨(p, x t p), ⟨Set.mem_univ p, Set.mem_biUnion (hFeas t).1 ⟨p, rfl⟩⟩, rfl⟩,
        ?_⟩
      dsimp only [eval]; simp only [↓reduceIte, sub_pos]
      exact Classical.choose_spec h.2
    · refine ⟨Or.inl ⟨x t, (hFeas t).1, rfl⟩, ?_⟩
      dsimp only [eval]; simp
  obtain ⟨_, hNontermFin, hNcard, T, hTle, hDoneT⟩ :=
    Optimization.cuttingPlane_finite_termination hC eval (fun t ↦ (x t, Theta t))
      (fun _ ↦ 0) c done hCut hStep
  have hlbT : (inst.monotoneMasterObj (x T) (Theta T) : EReal) ≤ inst.bfepOptimalValue :=
    inst.monotoneMasterObj_le_bfepTotalCost_of_lb (hSound T)
      fun x' Θ' θ' hm' ↦ hMin T x' Θ' θ' hm'
  have htotT : inst.bfepTotalCost (x T) ≤ (inst.monotoneMasterObj (x T) (Theta T) : EReal) := by
    rw [bfepTotalCost_def, monotoneMasterObj_apply, ereal_coe_sum_alg]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add, EReal.coe_add, add_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right ?_ _) _)
      (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le _))
    rw [← inst.coe_toReal_operationalValue (hDoneT p).1, EReal.coe_le_coe_iff]
    exact (hDoneT p).2
  have hopt_le : inst.bfepOptimalValue ≤ inst.bfepTotalCost (x T) := by
    rw [bfepOptimalValue_def]
    exact sInf_le ⟨x T, (hFeas T).1, rfl⟩
  have hEq1 : (inst.monotoneMasterObj (x T) (Theta T) : EReal) = inst.bfepTotalCost (x T) :=
    le_antisymm (hlbT.trans hopt_le) htotT
  have hEq2 : inst.bfepTotalCost (x T) = inst.bfepOptimalValue :=
    le_antisymm (htotT.trans hlbT) hopt_le
  exact ⟨hC, hNontermFin, hNcard, T, hTle, hDoneT, hEq1, hEq2⟩

end BendersAlgorithm

end BFEPInstance

end Papers.arxiv_2508_05863
