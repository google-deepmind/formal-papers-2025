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

public import Papers.arxiv_2511_05418.Decomposition
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consensus ADMM with Bounds (CADMMB), Proposition 1, and Performance Guarantee

Formalizes Section 2.4 of Santosuosso et al. (`arXiv:2511.05418v1`):

1. Consensus ADMM Steps I–III (Eqs. `(26)`–`(29)`, `bare_jrnl_new_sample4.tex:431–462`) and
   preservation of pointwise dual balance along ADMM trajectories.
2. Initial LP-relaxation lower bound `J^{LB,0} \le J^\star`, forebay-fixed initial upper-bound
   restriction (`J^\star \le J^{UB,0}` with `b^{br} = 1` and Eq. `(9)` automatically satisfied),
   and fixed-binary LP quasi-projection upper bounds (`J^\star \le J(\boldsymbol{z}^{prj})` from
   fixed `(b^{br}, b^{oc})`, including binaries extracted from ADMM Step I).
3. Extended-real dual lower bound `D(\boldsymbol{\lambda}) = D^B(\boldsymbol{\lambda}) +
   \sum_{n,\omega} P_\omega D^H_{n,\omega}(\boldsymbol{\lambda}_{n,\omega}) : EReal`
   (Eqs. `(33)`–`(35)`, `bare_jrnl_new_sample4.tex:484–496`), including:
   - the repaired Proposition 1 (`dualLowerBound_le_centralizedOptVal`) under pointwise dual
     balance (as maintained by ADMM), without artificial boundedness-below guards;
   - the single-plant, single-scenario specialization where the paper's global-sum conditions
     (Eqs. `(30)`–`(32)`) suffice;
   - an explicit well-posed counterexample (`exists_counterexample_paper_prop1`) showing that the
     global weighted-sum conditions (Eqs. `(30)`–`(32)`) alone do not imply
     `D(\boldsymbol{\lambda}) \le J^\star` when `|N| \cdot |\Omega| \ge 2`.
4. The CADMMB termination gap (Eq. `(39)`, `bare_jrnl_new_sample4.tex:530–533`) and
   `\epsilon^{gap}`-suboptimality guarantee.

## Main declarations

- `CascadeVPP.admmHydroSubObj`, `CascadeVPP.admmBalancingSubObj`, `CascadeVPP.IsAdmmStepI`,
  `CascadeVPP.admmStepII`, `CascadeVPP.admmStepIII`, `CascadeVPP.IsAdmmTrajectory`.
- `CascadeVPP.IsPointwiseDualBalanced`, `CascadeVPP.SatisfiesPaperDualSumCondition`,
  `CascadeVPP.isPointwiseDualBalanced_admmStepIII`.
- `CascadeVPP.lpRelaxOptVal_le_centralizedOptVal`,
  `CascadeVPP.IsFixedBinaryLPFeasible`, `CascadeVPP.fixedBinaryLPOptVal`,
  `CascadeVPP.fixedBinaryLPOptVal_ge_centralizedOptVal`,
  `CascadeVPP.quasiProjection_ge_centralizedOptVal`,
  `CascadeVPP.quasiProjection_admm_ge_centralizedOptVal`,
  `CascadeVPP.IsInitialUpperRestrictedFeasible`, `CascadeVPP.initialUpperRestrictedOptVal`,
  `CascadeVPP.initialUpperRestrictedOptVal_ge_centralizedOptVal`.
- `CascadeVPP.dualBalancingSubVal`, `CascadeVPP.dualHydroSubVal`, `CascadeVPP.dualLowerBound`,
  `CascadeVPP.bddBelow_dualBalancingObj`, `CascadeVPP.dualLowerBound_le_centralizedOptVal`,
  `CascadeVPP.dualLowerBound_le_centralizedOptVal_of_admm`,
  `CascadeVPP.dualLowerBound_le_centralizedOptVal_one_plant_one_scenario`,
  `CascadeVPP.dualLowerBound_toReal_le_centralizedOptVal`, `exists_counterexample_paper_prop1`.
- `cadmmbGap`, `cadmmb_suboptimality_guarantee`, `cadmmb_profit_suboptimality_guarantee`,
  `cadmmb_suboptimality_guarantee_ereal`, `cadmmb_profit_suboptimality_guarantee_ereal`.

## Source correspondence

- `bare_jrnl_new_sample4.tex:427–543` (Eqs. `(26)`–`(39)`, and Proposition 1).

## Formalization Notes

- Proposition 1 (Eqs. `(30)`–`(32)`, `bare_jrnl_new_sample4.tex:475–527`):
  disproved in `exists_counterexample_paper_prop1` under global weighted-sum conditions alone;
  repaired in `CascadeVPP.dualLowerBound_le_centralizedOptVal` under pointwise dual balance.
- `dualBalancingSubVal`, `dualHydroSubVal`, and `dualLowerBound` take values in `EReal` because
  `IsHydroSubFeasible` faithfully imposes no box bounds on the upstream inflow copies
  `(qTrTildeUp, qBrTildeUp)`, so local dual subproblems can be unbounded below (`⊥ : EReal`) for
  `N ≥ 2`.
-/

public section

namespace Papers.arxiv_2511_05418

open Matrix

section ADMMAndDualBalance

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

/-- Zero balancing placeholder used solely to extract the first `5|T|` components of
`localCopyVec` (since `blockMaskMatrix` zeros out the final `|T|` balancing components). -/
@[expose] def zeroBalancingVar : BalancingVar N T Ω where
  e := 0
  deltaUp := 0
  deltaDown := 0
  pHBar := 0

/-- Objective of the local hydropower ADMM subproblem for plant `n` and scenario `ω`. -/
noncomputable def admmHydroSubObj (lam : DualMultiplier N T Ω) (ρ : ℝ)
    (zG : GlobalCouplingVar N T Ω) (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) : ℝ :=
  let vLocal := localCopyVec (zeroBalancingVar (N := N) (T := T) (Ω := Ω)) n zH ω
  let vGlobal := globalCouplingVec zG n ω
  ((blockMaskMatrix T).mulVec (dualVec lam n ω)) ⬝ᵥ vLocal +
    (ρ / 2) * ∑ p : Fin 6 × Fin T, ((blockMaskMatrix T).mulVec (vLocal - vGlobal) p) ^ 2

lemma admmHydroSubObj_def (lam : DualMultiplier N T Ω) (ρ : ℝ)
    (zG : GlobalCouplingVar N T Ω) (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) :
    admmHydroSubObj lam ρ zG n ω zH =
      let vLocal := localCopyVec (zeroBalancingVar (N := N) (T := T) (Ω := Ω)) n zH ω
      let vGlobal := globalCouplingVec zG n ω
      ((blockMaskMatrix T).mulVec (dualVec lam n ω)) ⬝ᵥ vLocal +
        (ρ / 2) * ∑ p : Fin 6 × Fin T,
          ((blockMaskMatrix T).mulVec (vLocal - vGlobal) p) ^ 2 := by rfl

/-- Objective of the global power balancing ADMM subproblem. -/
noncomputable def admmBalancingSubObj (lam : DualMultiplier N T Ω) (ρ : ℝ)
    (zG : GlobalCouplingVar N T Ω) (zB : BalancingVar N T Ω) : ℝ :=
  M.objective zB.e zB.deltaUp zB.deltaDown +
    ∑ n : Fin N, ∑ ω : Fin Ω,
      ((∑ t : Fin T, lam.barP n ω t * zB.pHBar n ω t) +
        (ρ / 2) * ∑ t : Fin T, (zB.pHBar n ω t - zG.pH n ω t) ^ 2)

lemma admmBalancingSubObj_def (lam : DualMultiplier N T Ω) (ρ : ℝ)
    (zG : GlobalCouplingVar N T Ω) (zB : BalancingVar N T Ω) :
    M.admmBalancingSubObj lam ρ zG zB =
      M.objective zB.e zB.deltaUp zB.deltaDown +
        ∑ n : Fin N, ∑ ω : Fin Ω,
          ((∑ t : Fin T, lam.barP n ω t * zB.pHBar n ω t) +
            (ρ / 2) * ∑ t : Fin T, (zB.pHBar n ω t - zG.pH n ω t) ^ 2) := by rfl

/-- ADMM Step I: local primal updates minimize the augmented subproblem objectives over
`\Gamma_{n,\omega}` and `\Xi`, respectively. -/
noncomputable def IsAdmmStepI [NeZero T] (ρ : ℝ) (lamk : DualMultiplier N T Ω)
    (zGk : GlobalCouplingVar N T Ω) (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) : Prop :=
  M.IsBalancingFeasible zBNext ∧
  IsMinOn (M.admmBalancingSubObj lamk ρ zGk) {zB | M.IsBalancingFeasible zB} zBNext ∧
  (∀ n ω, M.IsHydroSubFeasible n ω (zHNext n ω) ∧
    IsMinOn (admmHydroSubObj lamk ρ zGk n ω) {zH | M.IsHydroSubFeasible n ω zH} (zHNext n ω))

lemma isAdmmStepI_def [NeZero T] (ρ : ℝ) (lamk : DualMultiplier N T Ω)
    (zGk : GlobalCouplingVar N T Ω) (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) :
    M.IsAdmmStepI ρ lamk zGk zBNext zHNext ↔
      M.IsBalancingFeasible zBNext ∧
      IsMinOn (M.admmBalancingSubObj lamk ρ zGk) {zB | M.IsBalancingFeasible zB} zBNext ∧
      (∀ n ω, M.IsHydroSubFeasible n ω (zHNext n ω) ∧
        IsMinOn (admmHydroSubObj lamk ρ zGk n ω)
          {zH | M.IsHydroSubFeasible n ω zH} (zHNext n ω)) := by rfl

/-- ADMM Step II: global primal averaging update. At the downstream boundary `n = N - 1`, there is
no downstream plant `n + 1`, so the global outflow equals `(zHNext n ω).qTrBar` and
`(zHNext n ω).qBrBar`. -/
noncomputable def admmStepII (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) : GlobalCouplingVar N T Ω where
  qTr n ω t :=
    if h : n.val + 1 < N then
      ((zHNext n ω).qTrBar t + (zHNext ⟨n.val + 1, h⟩ ω).qTrTildeUp t) / 2
    else
      (zHNext n ω).qTrBar t
  qBr n ω t :=
    if h : n.val + 1 < N then
      ((zHNext n ω).qBrBar t + (zHNext ⟨n.val + 1, h⟩ ω).qBrTildeUp t) / 2
    else
      (zHNext n ω).qBrBar t
  pH n ω t := (zBNext.pHBar n ω t + (zHNext n ω).pHTilde t) / 2

lemma admmStepII_def (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) :
    admmStepII zBNext zHNext =
      { qTr := fun n ω t ↦
          if h : n.val + 1 < N then
            ((zHNext n ω).qTrBar t + (zHNext ⟨n.val + 1, h⟩ ω).qTrTildeUp t) / 2
          else (zHNext n ω).qTrBar t
        qBr := fun n ω t ↦
          if h : n.val + 1 < N then
            ((zHNext n ω).qBrBar t + (zHNext ⟨n.val + 1, h⟩ ω).qBrTildeUp t) / 2
          else (zHNext n ω).qBrBar t
        pH := fun n ω t ↦ (zBNext.pHBar n ω t + (zHNext n ω).pHTilde t) / 2 } := by rfl

/-- ADMM Step III: dual variable ascent update. -/
def admmStepIII (lamk : DualMultiplier N T Ω) (ρ : ℝ) (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n))
    (zGNext : GlobalCouplingVar N T Ω) : DualMultiplier N T Ω where
  tildeTrUp n ω t :=
    if _hn : 0 < n.val then
      lamk.tildeTrUp n ω t +
        ρ * ((zHNext n ω).qTrTildeUp t -
          zGNext.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t)
    else
      lamk.tildeTrUp n ω t
  tildeBrUp n ω t :=
    if _hn : 0 < n.val then
      lamk.tildeBrUp n ω t +
        ρ * ((zHNext n ω).qBrTildeUp t -
          zGNext.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t)
    else
      lamk.tildeBrUp n ω t
  barTr n ω t := lamk.barTr n ω t + ρ * ((zHNext n ω).qTrBar t - zGNext.qTr n ω t)
  barBr n ω t := lamk.barBr n ω t + ρ * ((zHNext n ω).qBrBar t - zGNext.qBr n ω t)
  tildeP n ω t := lamk.tildeP n ω t + ρ * ((zHNext n ω).pHTilde t - zGNext.pH n ω t)
  barP n ω t := lamk.barP n ω t + ρ * (zBNext.pHBar n ω t - zGNext.pH n ω t)

lemma admmStepIII_def (lamk : DualMultiplier N T Ω) (ρ : ℝ) (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n))
    (zGNext : GlobalCouplingVar N T Ω) :
    admmStepIII lamk ρ zBNext zHNext zGNext =
      { tildeTrUp := fun n ω t ↦
          if _hn : 0 < n.val then
            lamk.tildeTrUp n ω t +
              ρ * ((zHNext n ω).qTrTildeUp t -
                zGNext.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t)
          else lamk.tildeTrUp n ω t
        tildeBrUp := fun n ω t ↦
          if _hn : 0 < n.val then
            lamk.tildeBrUp n ω t +
              ρ * ((zHNext n ω).qBrTildeUp t -
                zGNext.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t)
          else lamk.tildeBrUp n ω t
        barTr := fun n ω t ↦ lamk.barTr n ω t + ρ * ((zHNext n ω).qTrBar t - zGNext.qTr n ω t)
        barBr := fun n ω t ↦ lamk.barBr n ω t + ρ * ((zHNext n ω).qBrBar t - zGNext.qBr n ω t)
        tildeP := fun n ω t ↦ lamk.tildeP n ω t + ρ * ((zHNext n ω).pHTilde t - zGNext.pH n ω t)
        barP := fun n ω t ↦ lamk.barP n ω t + ρ * (zBNext.pHBar n ω t - zGNext.pH n ω t) } := by
  rfl

/-- A trajectory of consensus ADMM iterates `(zB_k, zH_k, zG_k, lam_k)` with positive penalty
sequence `ρ_k`. -/
noncomputable def IsAdmmTrajectory [NeZero T] (ρ : ℕ → ℝ)
    (zB : ℕ → BalancingVar N T Ω)
    (zH : ℕ → ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n))
    (zG : ℕ → GlobalCouplingVar N T Ω)
    (lam : ℕ → DualMultiplier N T Ω) : Prop :=
  ∀ k : ℕ,
    0 < ρ k ∧
    M.IsAdmmStepI (ρ k) (lam k) (zG k) (zB (k + 1)) (zH (k + 1)) ∧
    zG (k + 1) = admmStepII (zB (k + 1)) (zH (k + 1)) ∧
    lam (k + 1) = admmStepIII (lam k) (ρ k) (zB (k + 1)) (zH (k + 1)) (zG (k + 1))

lemma isAdmmTrajectory_def [NeZero T] (ρ : ℕ → ℝ)
    (zB : ℕ → BalancingVar N T Ω)
    (zH : ℕ → ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n))
    (zG : ℕ → GlobalCouplingVar N T Ω)
    (lam : ℕ → DualMultiplier N T Ω) :
    M.IsAdmmTrajectory ρ zB zH zG lam ↔
      ∀ k : ℕ,
        0 < ρ k ∧
        M.IsAdmmStepI (ρ k) (lam k) (zG k) (zB (k + 1)) (zH (k + 1)) ∧
        zG (k + 1) = admmStepII (zB (k + 1)) (zH (k + 1)) ∧
        lam (k + 1) = admmStepIII (lam k) (ρ k) (zB (k + 1)) (zH (k + 1)) (zG (k + 1)) :=
  Iff.rfl

/-- Global probability-weighted sum conditions for dual multipliers together with zero
cascade-boundary multipliers. -/
def SatisfiesPaperDualSumCondition [NeZero N] (lam : DualMultiplier N T Ω) : Prop :=
  (∀ ω t, lam.tildeTrUp ⟨0, NeZero.pos N⟩ ω t = 0 ∧
    lam.tildeBrUp ⟨0, NeZero.pos N⟩ ω t = 0) ∧
  (∀ ω t, lam.barTr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0 ∧
    lam.barBr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0) ∧
  (∀ t : Fin T,
    ∑ n : Fin N, ∑ ω : Fin Ω, M.prob ω * (lam.barP n ω t + lam.tildeP n ω t) = 0) ∧
  (∀ t : Fin T,
    ∑ n : Fin N, ∑ ω : Fin Ω,
      M.prob ω * (lam.barTr n ω t +
        if h : n.val + 1 < N then lam.tildeTrUp ⟨n.val + 1, h⟩ ω t else 0) = 0) ∧
  (∀ t : Fin T,
    ∑ n : Fin N, ∑ ω : Fin Ω,
      M.prob ω * (lam.barBr n ω t +
        if h : n.val + 1 < N then lam.tildeBrUp ⟨n.val + 1, h⟩ ω t else 0) = 0)

lemma satisfiesPaperDualSumCondition_def [NeZero N] (lam : DualMultiplier N T Ω) :
    M.SatisfiesPaperDualSumCondition lam ↔
      (∀ ω t, lam.tildeTrUp ⟨0, NeZero.pos N⟩ ω t = 0 ∧
        lam.tildeBrUp ⟨0, NeZero.pos N⟩ ω t = 0) ∧
      (∀ ω t, lam.barTr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0 ∧
        lam.barBr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0) ∧
      (∀ t : Fin T,
        ∑ n : Fin N, ∑ ω : Fin Ω, M.prob ω * (lam.barP n ω t + lam.tildeP n ω t) = 0) ∧
      (∀ t : Fin T,
        ∑ n : Fin N, ∑ ω : Fin Ω,
          M.prob ω * (lam.barTr n ω t +
            if h : n.val + 1 < N then lam.tildeTrUp ⟨n.val + 1, h⟩ ω t else 0) = 0) ∧
      (∀ t : Fin T,
        ∑ n : Fin N, ∑ ω : Fin Ω,
          M.prob ω * (lam.barBr n ω t +
            if h : n.val + 1 < N then lam.tildeBrUp ⟨n.val + 1, h⟩ ω t else 0) = 0) := by rfl

/-- Pointwise per-`(n, ω)` dual-balance condition (the true invariant maintained by consensus
ADMM Steps II–III): dual multipliers on every consensus pair sum to zero individually, and
unpaired cascade-boundary multipliers vanish. -/
def IsPointwiseDualBalanced [NeZero N] (lam : DualMultiplier N T Ω) : Prop :=
  (∀ ω t, lam.tildeTrUp ⟨0, NeZero.pos N⟩ ω t = 0 ∧
    lam.tildeBrUp ⟨0, NeZero.pos N⟩ ω t = 0) ∧
  (∀ ω t, lam.barTr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0 ∧
    lam.barBr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0) ∧
  (∀ n ω t, lam.barP n ω t + lam.tildeP n ω t = 0) ∧
  (∀ (k : ℕ) (hk : k + 1 < N) (ω : Fin Ω) (t : Fin T),
    lam.barTr ⟨k, Nat.lt_of_le_of_lt (Nat.le_succ k) hk⟩ ω t +
      lam.tildeTrUp ⟨k + 1, hk⟩ ω t = 0 ∧
    lam.barBr ⟨k, Nat.lt_of_le_of_lt (Nat.le_succ k) hk⟩ ω t +
      lam.tildeBrUp ⟨k + 1, hk⟩ ω t = 0)

lemma isPointwiseDualBalanced_def [NeZero N] (lam : DualMultiplier N T Ω) :
    IsPointwiseDualBalanced (N := N) lam ↔
      (∀ ω t, lam.tildeTrUp ⟨0, NeZero.pos N⟩ ω t = 0 ∧
        lam.tildeBrUp ⟨0, NeZero.pos N⟩ ω t = 0) ∧
      (∀ ω t, lam.barTr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0 ∧
        lam.barBr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0) ∧
      (∀ n ω t, lam.barP n ω t + lam.tildeP n ω t = 0) ∧
      (∀ (k : ℕ) (hk : k + 1 < N) (ω : Fin Ω) (t : Fin T),
        lam.barTr ⟨k, Nat.lt_of_le_of_lt (Nat.le_succ k) hk⟩ ω t +
          lam.tildeTrUp ⟨k + 1, hk⟩ ω t = 0 ∧
        lam.barBr ⟨k, Nat.lt_of_le_of_lt (Nat.le_succ k) hk⟩ ω t +
          lam.tildeBrUp ⟨k + 1, hk⟩ ω t = 0) := Iff.rfl

/-- Pointwise dual balance implies the global probability-weighted sum condition. -/
theorem IsPointwiseDualBalanced.satisfiesPaperDualSumCondition [NeZero N]
    {lam : DualMultiplier N T Ω} (hBal : IsPointwiseDualBalanced (N := N) lam) :
    M.SatisfiesPaperDualSumCondition lam := by
  rcases hBal with ⟨h0, hLast, hP, hHyd⟩
  refine ⟨h0, hLast, ?_, ?_, ?_⟩
  · intro t
    simp [hP]
  · intro t
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun ω _ ↦ ?_
    split_ifs with h
    · have := (hHyd n.val h ω t).1
      have hn : (⟨n.val, Nat.lt_of_le_of_lt (Nat.le_succ _) h⟩ : Fin N) = n := Fin.ext rfl
      rw [hn] at this
      simp [this]
    · have hnLt := n.isLt
      have hEq : n = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
        ext; dsimp only; omega
      rw [hEq, (hLast ω t).1]
      ring
  · intro t
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun ω _ ↦ ?_
    split_ifs with h
    · have := (hHyd n.val h ω t).2
      have hn : (⟨n.val, Nat.lt_of_le_of_lt (Nat.le_succ _) h⟩ : Fin N) = n := Fin.ext rfl
      rw [hn] at this
      simp [this]
    · have hnLt := n.isLt
      have hEq : n = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
        ext; dsimp only; omega
      rw [hEq, (hLast ω t).2]
      ring

/-- Zero dual multipliers satisfy `IsPointwiseDualBalanced`. -/
theorem isPointwiseDualBalanced_zero [NeZero N] :
    IsPointwiseDualBalanced (N := N) (T := T) (Ω := Ω)
      { tildeTrUp := 0, tildeBrUp := 0, barTr := 0, barBr := 0, tildeP := 0, barP := 0 } := by
  refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ by norm_num,
    fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Consensus ADMM Steps II and III preserve `IsPointwiseDualBalanced`. -/
theorem isPointwiseDualBalanced_admmStepIII [NeZero N] {lamk : DualMultiplier N T Ω}
    (hBal : IsPointwiseDualBalanced (N := N) lamk) (ρ : ℝ) (zBNext : BalancingVar N T Ω)
    (zHNext : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)) :
    IsPointwiseDualBalanced (N := N)
      (admmStepIII lamk ρ zBNext zHNext (admmStepII zBNext zHNext)) := by
  rcases hBal with ⟨h0, hLast, hP, hHyd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω t
    simpa [admmStepIII] using h0 ω t
  · intro ω t
    have hnot : ¬ (N - 1 + 1 < N) := by have := NeZero.pos N; omega
    simp only [admmStepIII, admmStepII, hnot, ↓reduceDIte, sub_self, mul_zero, add_zero]
    exact hLast ω t
  · intro n ω t
    simp only [admmStepIII, admmStepII]
    linarith [hP n ω t]
  · intro k hk ω t
    have hkLt : k < N := Nat.lt_of_le_of_lt (Nat.le_succ k) hk
    have hkSuccPos : 0 < k + 1 := Nat.succ_pos k
    have hk' : k + 1 - 1 + 1 < N := by omega
    have hqTr1 :
        (zHNext ⟨k + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ ω).qTrBar t =
          (zHNext ⟨k, hkLt⟩ ω).qTrBar t := rfl
    have hqTr2 :
        (zHNext ⟨k + 1 - 1 + 1, hk'⟩ ω).qTrTildeUp t =
          (zHNext ⟨k + 1, hk⟩ ω).qTrTildeUp t := rfl
    have hqBr1 :
        (zHNext ⟨k + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ ω).qBrBar t =
          (zHNext ⟨k, hkLt⟩ ω).qBrBar t := rfl
    have hqBr2 :
        (zHNext ⟨k + 1 - 1 + 1, hk'⟩ ω).qBrTildeUp t =
          (zHNext ⟨k + 1, hk⟩ ω).qBrTildeUp t := rfl
    have ⟨htr, hbr⟩ := hHyd k hk ω t
    simp only [admmStepIII, admmStepII, hk, hk', hkSuccPos, ↓reduceDIte]
    rw [hqTr1, hqTr2, hqBr1, hqBr2]
    exact ⟨by linarith, by linarith⟩

/-- Along any ADMM trajectory starting from a pointwise dual-balanced multiplier `lam 0`, every
iterate `lam k` satisfies `IsPointwiseDualBalanced`. -/
theorem IsAdmmTrajectory.isPointwiseDualBalanced [NeZero N] [NeZero T] {ρ : ℕ → ℝ}
    {zB : ℕ → BalancingVar N T Ω}
    {zH : ℕ → ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)}
    {zG : ℕ → GlobalCouplingVar N T Ω}
    {lam : ℕ → DualMultiplier N T Ω}
    (hTraj : M.IsAdmmTrajectory ρ zB zH zG lam)
    (hInit : IsPointwiseDualBalanced (N := N) (lam 0)) (k : ℕ) :
    IsPointwiseDualBalanced (N := N) (lam k) := by
  induction k with
  | zero => exact hInit
  | succ k ih =>
    rcases hTraj k with ⟨_, _, hG, hL⟩
    rw [hL, hG]
    exact isPointwiseDualBalanced_admmStepIII ih (ρ k) (zB (k + 1)) (zH (k + 1))

end CascadeVPP

end ADMMAndDualBalance

section InitialAndUpperBounds

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

/-- The initial LP relaxation lower bound satisfies `J^{LB,0} \le J^\star` whenever the
centralized MILP is feasible and its LP relaxation objective is bounded below. -/
theorem lpRelaxOptVal_le_centralizedOptVal [NeZero T]
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    (hBdd : BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedLPRelaxFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown}) :
    M.lpRelaxOptVal ≤ M.centralizedOptVal := by
  rw [lpRelaxOptVal_def, centralizedOptVal_def]
  refine csInf_le_csInf hBdd ?_ ?_
  · obtain ⟨z, hz⟩ := hFeas
    exact ⟨M.objective z.e z.deltaUp z.deltaDown, z, hz, rfl⟩
  · rintro val ⟨z, hz, rfl⟩
    exact ⟨z, hz.lpRelax, rfl⟩

/-- Feasible set of the fixed-binary quasi-projection LP formed by fixing the binary variables
`(b^{br}, b^{oc})` of the centralized LP relaxation to fixed values `(bBrFix, bOcFix)`. -/
noncomputable def IsFixedBinaryLPFeasible [NeZero T]
    (bBrFix : Fin N → Fin Ω → Fin T → ℝ)
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ)
    (z : CentralizedVar N T Ω sOc) : Prop :=
  M.IsCentralizedLPRelaxFeasible z ∧ z.bBr = bBrFix ∧ z.bOc = bOcFix

lemma isFixedBinaryLPFeasible_def [NeZero T]
    (bBrFix : Fin N → Fin Ω → Fin T → ℝ)
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ)
    (z : CentralizedVar N T Ω sOc) :
    M.IsFixedBinaryLPFeasible bBrFix bOcFix z ↔
      M.IsCentralizedLPRelaxFeasible z ∧ z.bBr = bBrFix ∧ z.bOc = bOcFix := by rfl

/-- Any schedule feasible for the fixed-binary LP with binary `(bBrFix, bOcFix)` is feasible
for the full centralized MILP. -/
theorem IsFixedBinaryLPFeasible.isCentralizedFeasible [NeZero T] {M : CascadeVPP N T Ω sOc}
    {bBrFix : Fin N → Fin Ω → Fin T → ℝ}
    {bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ}
    {z : CentralizedVar N T Ω sOc} (hz : M.IsFixedBinaryLPFeasible bBrFix bOcFix z)
    (hbBr : ∀ n ω t, Optimization.IsBinary (bBrFix n ω t))
    (hbOc : ∀ n ω t i, Optimization.IsBinary (bOcFix n ω t i)) :
    M.IsCentralizedFeasible z := by
  rw [isFixedBinaryLPFeasible_def, isCentralizedLPRelaxFeasible_def] at hz
  rcases hz with ⟨⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10⟩, hzBr, hzOc⟩
  rw [isCentralizedFeasible_def]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun n ω t ↦ ?_, h9, h10⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hzBr]; exact hbBr n ω t
  · rw [hzOc]; exact hbOc n ω t i

/-- Optimal value of the fixed-binary quasi-projection LP. -/
noncomputable def fixedBinaryLPOptVal [NeZero T]
    (bBrFix : Fin N → Fin Ω → Fin T → ℝ)
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
    M.IsFixedBinaryLPFeasible bBrFix bOcFix z ∧ val = M.objective z.e z.deltaUp z.deltaDown}

lemma fixedBinaryLPOptVal_def [NeZero T]
    (bBrFix : Fin N → Fin Ω → Fin T → ℝ)
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ) :
    M.fixedBinaryLPOptVal bBrFix bOcFix =
      sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
        M.IsFixedBinaryLPFeasible bBrFix bOcFix z ∧
          val = M.objective z.e z.deltaUp z.deltaDown} := by rfl

/-- The optimal objective of any nonempty fixed-binary LP (with binary fixed variables) bounds
`J^\star` from above: `J^\star \le J^{fixedLP}`. -/
theorem fixedBinaryLPOptVal_ge_centralizedOptVal [NeZero T]
    (hBdd : BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown})
    {bBrFix : Fin N → Fin Ω → Fin T → ℝ}
    {bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ}
    (hbBr : ∀ n ω t, Optimization.IsBinary (bBrFix n ω t))
    (hbOc : ∀ n ω t i, Optimization.IsBinary (bOcFix n ω t i))
    (hNonempty : ∃ z : CentralizedVar N T Ω sOc, M.IsFixedBinaryLPFeasible bBrFix bOcFix z) :
    M.centralizedOptVal ≤ M.fixedBinaryLPOptVal bBrFix bOcFix := by
  rw [centralizedOptVal_def, fixedBinaryLPOptVal_def]
  refine csInf_le_csInf hBdd ?_ ?_
  · obtain ⟨z, hz⟩ := hNonempty
    exact ⟨M.objective z.e z.deltaUp z.deltaDown, z, hz, rfl⟩
  · rintro val ⟨z, hz, rfl⟩
    exact ⟨z, hz.isCentralizedFeasible hbBr hbOc, rfl⟩

/-- Quasi-projection upper bound: any schedule `zPrj` obtained by projecting onto the fixed-binary
LP with binary `(bBrFix, bOcFix)` satisfies `J^\star \le J(\boldsymbol{z}^{prj})`. -/
theorem quasiProjection_ge_centralizedOptVal [NeZero T]
    (hBdd : BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown})
    {bBrFix : Fin N → Fin Ω → Fin T → ℝ}
    {bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ}
    (hbBr : ∀ n ω t, Optimization.IsBinary (bBrFix n ω t))
    (hbOc : ∀ n ω t i, Optimization.IsBinary (bOcFix n ω t i))
    {zPrj : CentralizedVar N T Ω sOc}
    (hzPrj : M.IsFixedBinaryLPFeasible bBrFix bOcFix zPrj) :
    M.centralizedOptVal ≤ M.objective zPrj.e zPrj.deltaUp zPrj.deltaDown := by
  rw [centralizedOptVal_def]
  exact csInf_le hBdd ⟨zPrj, hzPrj.isCentralizedFeasible hbBr hbOc, rfl⟩

/-- Quasi-projection upper bound along an ADMM iterate: fixing the binary variables to those of
the local hydropower subproblem solutions `zH` (`\boldsymbol{z}^{prj,k}` feasible in the
fixed-binary LP) yields a valid upper bound `J^\star \le J(\boldsymbol{z}^{prj,k})`. -/
theorem quasiProjection_admm_ge_centralizedOptVal [NeZero T]
    (hBdd : BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown})
    {zH : ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)}
    (hzH : ∀ n ω, M.IsHydroSubFeasible n ω (zH n ω))
    {zPrj : CentralizedVar N T Ω sOc}
    (hzPrj : M.IsFixedBinaryLPFeasible
      (fun n ω t ↦ (zH n ω).bBr t) (fun n ω t ↦ (zH n ω).bOc t) zPrj) :
    M.centralizedOptVal ≤ M.objective zPrj.e zPrj.deltaUp zPrj.deltaDown := by
  simp only [isHydroSubFeasible_def, satisfiesLocalHydroPlant_def] at hzH
  exact M.quasiProjection_ge_centralizedOptVal hBdd
    (fun n ω t ↦ ((hzH n ω).2.2.2 t).2.2.2.2.2.1)
    (fun n ω t i ↦ ((hzH n ω).2.2.2 t).2.2.2.2.2.2 i) hzPrj

/-- Forebay-fixed initial upper-bound LP restriction: fixes operational-curve segment binaries
`b^{oc} = bOcFix`, fixes forebay water levels to the segment maximum (`z^{fbl} = \sum_i
\overline{Z}^{fbl}_{n,i} b^{oc}_{n,\omega,t,i}`), and fixes barrage safety binaries to
`b^{br} = 1` (so the barrage safety capacity constraint holds automatically and can be
neglected). -/
noncomputable def IsInitialUpperRestrictedFeasible [NeZero T]
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ)
    (z : CentralizedVar N T Ω sOc) : Prop :=
  (∀ n ω,
    M.SatisfiesForebayDynamics
      (fun t ↦ M.inflow z.qBr z.qTr n ω t)
      (fun t ↦ z.qBr n ω t + z.qTr n ω t) (z.zFbl n ω) n ω) ∧
  (∀ n ω, M.SatisfiesRampLimit (z.qTr n ω) n ω) ∧
  (∀ n ω t,
    M.SatisfiesOperationalCurve n (M.inflow z.qBr z.qTr n ω t) (z.zFbl n ω t)
      (z.bOc n ω t)) ∧
  (∀ n ω t, z.bBr n ω t * M.qBrMin n ≤ z.qBr n ω t ∧ z.qBr n ω t ≤ z.bBr n ω t * M.mBr) ∧
  (∀ n ω t, M.SatisfiesTurbineBounds (z.qTr n ω t) n) ∧
  (∀ n ω t, M.SatisfiesMcCormickHydro (z.pH n ω t) (z.qTr n ω t) (M.head z.zFbl n ω t) n) ∧
  (∀ n ω t, M.SatisfiesPowerLimits (z.pH n ω t) n ω t) ∧
  (∀ n ω t, z.bBr n ω t = 1) ∧
  z.bOc = bOcFix ∧
  (∀ n ω t, z.zFbl n ω t = ∑ i : Fin (sOc n), M.zFblSegMax n i * z.bOc n ω t i) ∧
  (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ z.pH n ω t) (z.e ω t)
    (z.deltaUp ω t) (z.deltaDown ω t) ω t) ∧
  (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ z.e ω t) t)

lemma isInitialUpperRestrictedFeasible_def [NeZero T]
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ)
    (z : CentralizedVar N T Ω sOc) :
    M.IsInitialUpperRestrictedFeasible bOcFix z ↔
      (∀ n ω,
        M.SatisfiesForebayDynamics
          (fun t ↦ M.inflow z.qBr z.qTr n ω t)
          (fun t ↦ z.qBr n ω t + z.qTr n ω t) (z.zFbl n ω) n ω) ∧
      (∀ n ω, M.SatisfiesRampLimit (z.qTr n ω) n ω) ∧
      (∀ n ω t,
        M.SatisfiesOperationalCurve n (M.inflow z.qBr z.qTr n ω t) (z.zFbl n ω t)
          (z.bOc n ω t)) ∧
      (∀ n ω t, z.bBr n ω t * M.qBrMin n ≤ z.qBr n ω t ∧ z.qBr n ω t ≤ z.bBr n ω t * M.mBr) ∧
      (∀ n ω t, M.SatisfiesTurbineBounds (z.qTr n ω t) n) ∧
      (∀ n ω t, M.SatisfiesMcCormickHydro (z.pH n ω t) (z.qTr n ω t) (M.head z.zFbl n ω t) n) ∧
      (∀ n ω t, M.SatisfiesPowerLimits (z.pH n ω t) n ω t) ∧
      (∀ n ω t, z.bBr n ω t = 1) ∧
      z.bOc = bOcFix ∧
      (∀ n ω t, z.zFbl n ω t = ∑ i : Fin (sOc n), M.zFblSegMax n i * z.bOc n ω t i) ∧
      (∀ ω t, M.SatisfiesPowerBalance (fun n ↦ z.pH n ω t) (z.e ω t)
        (z.deltaUp ω t) (z.deltaDown ω t) ω t) ∧
      (∀ t, M.SatisfiesBiddingCurveMonotonicity (fun ω ↦ z.e ω t) t) := by rfl

/-- Every schedule satisfying the forebay-fixed initial restriction (`z^{fbl} =
\sum_i \overline{Z}^{fbl}_{n,i} b^{oc}_i`, `b^{br} = 1`, binary `b^{oc} = bOcFix`)
automatically satisfies the barrage safety capacity constraint and is centralized-MILP feasible. -/
theorem IsInitialUpperRestrictedFeasible.isCentralizedFeasible [NeZero T]
    {M : CascadeVPP N T Ω sOc}
    {bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ}
    {z : CentralizedVar N T Ω sOc}
    (hz : M.IsInitialUpperRestrictedFeasible bOcFix z)
    (hbOc : ∀ n ω t i, Optimization.IsBinary (bOcFix n ω t i)) :
    M.IsCentralizedFeasible z := by
  rcases hz with ⟨hDyn, hRamp, hOc, hBrBox, hTr, hMc, hP, hBrOne, hOcFix, hZMax, hBal, hMon⟩
  rw [isCentralizedFeasible_def]
  refine ⟨hDyn, hRamp, hOc, fun n ω t ↦ ?_, hTr, hMc, hP, fun n ω t ↦ ?_, hBal, hMon⟩
  · rw [satisfiesBarrageSafety_def]
    refine ⟨(hBrBox n ω t).1, (hBrBox n ω t).2, ?_⟩
    rw [hZMax n ω t, sub_self, zero_div, sub_zero, hBrOne n ω t]
  · refine ⟨?_, fun i ↦ ?_⟩
    · rw [hBrOne n ω t]; exact Optimization.isBinary_one
    · rw [hOcFix]; exact hbOc n ω t i

/-- Optimal value `J^{UB,0}` of the forebay-fixed initial upper-bound LP restriction. -/
noncomputable def initialUpperRestrictedOptVal [NeZero T]
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
    M.IsInitialUpperRestrictedFeasible bOcFix z ∧ val = M.objective z.e z.deltaUp z.deltaDown}

lemma initialUpperRestrictedOptVal_def [NeZero T]
    (bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ) :
    M.initialUpperRestrictedOptVal bOcFix =
      sInf {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
        M.IsInitialUpperRestrictedFeasible bOcFix z ∧
          val = M.objective z.e z.deltaUp z.deltaDown} := by rfl

/-- Initial upper bound: `J^\star \le J^{UB,0}` for the forebay-fixed / `b^{br} = 1`
LP restriction whenever it is nonempty and the centralized objective is bounded below. -/
theorem initialUpperRestrictedOptVal_ge_centralizedOptVal [NeZero T]
    (hBdd : BddBelow {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown})
    {bOcFix : ∀ n, Fin Ω → Fin T → Fin (sOc n) → ℝ}
    (hbOc : ∀ n ω t i, Optimization.IsBinary (bOcFix n ω t i))
    (hNonempty : ∃ z : CentralizedVar N T Ω sOc, M.IsInitialUpperRestrictedFeasible bOcFix z) :
    M.centralizedOptVal ≤ M.initialUpperRestrictedOptVal bOcFix := by
  rw [centralizedOptVal_def, initialUpperRestrictedOptVal_def]
  refine csInf_le_csInf hBdd ?_ ?_
  · obtain ⟨z, hz⟩ := hNonempty
    exact ⟨M.objective z.e z.deltaUp z.deltaDown, z, hz, rfl⟩
  · rintro val ⟨z, hz, rfl⟩
    exact ⟨z, hz.isCentralizedFeasible hbOc, rfl⟩

end CascadeVPP

end InitialAndUpperBounds

section DualLowerBoundAndProposition1

namespace CascadeVPP

variable {N T Ω : ℕ} {sOc : Fin N → ℕ} (M : CascadeVPP N T Ω sOc)

/-- Objective inside the balancing dual subproblem `D^B(\boldsymbol{\lambda})`. -/
def dualBalancingObj (lam : DualMultiplier N T Ω) (zB : BalancingVar N T Ω) : ℝ :=
  M.objective zB.e zB.deltaUp zB.deltaDown +
    ∑ n : Fin N, ∑ ω : Fin Ω, ∑ t : Fin T, M.prob ω * lam.barP n ω t * zB.pHBar n ω t

lemma dualBalancingObj_def (lam : DualMultiplier N T Ω) (zB : BalancingVar N T Ω) :
    M.dualBalancingObj lam zB =
      M.objective zB.e zB.deltaUp zB.deltaDown +
        ∑ n : Fin N, ∑ ω : Fin Ω, ∑ t : Fin T,
          M.prob ω * lam.barP n ω t * zB.pHBar n ω t := by rfl

/-- Balancing dual subproblem value `D^B(\boldsymbol{\lambda})` in `EReal`
(Eq. `(33)`, `bare_jrnl_new_sample4.tex:484–486`). -/
noncomputable def dualBalancingSubVal (lam : DualMultiplier N T Ω) : EReal :=
  sInf {v : EReal | ∃ zB : BalancingVar N T Ω,
    M.IsBalancingFeasible zB ∧ v = (M.dualBalancingObj lam zB : EReal)}

lemma dualBalancingSubVal_def (lam : DualMultiplier N T Ω) :
    M.dualBalancingSubVal lam =
      sInf {v : EReal | ∃ zB : BalancingVar N T Ω,
        M.IsBalancingFeasible zB ∧ v = (M.dualBalancingObj lam zB : EReal)} := by rfl

/-- Objective inside the local hydropower dual subproblem
`D^H_{n,\omega}(\boldsymbol{\lambda}_{n,\omega})`. -/
noncomputable def dualHydroSubObj (lam : DualMultiplier N T Ω) (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) : ℝ :=
  ((blockMaskMatrix T).mulVec (dualVec lam n ω)) ⬝ᵥ
    localCopyVec (@zeroBalancingVar N T Ω) n zH ω

lemma dualHydroSubObj_def (lam : DualMultiplier N T Ω) (n : Fin N) (ω : Fin Ω)
    (zH : HydroSubVar T (sOc n)) :
    dualHydroSubObj lam n ω zH =
      ((blockMaskMatrix T).mulVec (dualVec lam n ω)) ⬝ᵥ
        localCopyVec (@zeroBalancingVar N T Ω) n zH ω := by rfl

/-- Local hydropower dual subproblem value `D^H_{n,\omega}(\boldsymbol{\lambda}_{n,\omega})`
in `EReal` (Eq. `(34)`, `bare_jrnl_new_sample4.tex:488–492`). -/
noncomputable def dualHydroSubVal [NeZero T] (lam : DualMultiplier N T Ω) (n : Fin N)
    (ω : Fin Ω) : EReal :=
  sInf {v : EReal | ∃ zH : HydroSubVar T (sOc n),
    M.IsHydroSubFeasible n ω zH ∧ v = (dualHydroSubObj lam n ω zH : EReal)}

lemma dualHydroSubVal_def [NeZero T] (lam : DualMultiplier N T Ω) (n : Fin N) (ω : Fin Ω) :
    M.dualHydroSubVal lam n ω =
      sInf {v : EReal | ∃ zH : HydroSubVar T (sOc n),
        M.IsHydroSubFeasible n ω zH ∧ v = (dualHydroSubObj lam n ω zH : EReal)} := by rfl

/-- Total dual lower bound `D(\boldsymbol{\lambda}) = D^B(\boldsymbol{\lambda}) +
\sum_{n,\omega} P_\omega D^H_{n,\omega}(\boldsymbol{\lambda}_{n,\omega})` in `EReal`
(Eq. `(35)`, `bare_jrnl_new_sample4.tex:494–496`). -/
noncomputable def dualLowerBound [NeZero T] (lam : DualMultiplier N T Ω) : EReal :=
  M.dualBalancingSubVal lam +
    ∑ n : Fin N, ∑ ω : Fin Ω, (M.prob ω : EReal) * M.dualHydroSubVal lam n ω

lemma dualLowerBound_def [NeZero T] (lam : DualMultiplier N T Ω) :
    M.dualLowerBound lam =
      M.dualBalancingSubVal lam +
        ∑ n : Fin N, ∑ ω : Fin Ω, (M.prob ω : EReal) * M.dualHydroSubVal lam n ω := by rfl

/-- Boundedness below of `dualBalancingObj` on `\Xi` under nonnegative probabilities and
standard dual-pricing inequalities. -/
theorem bddBelow_dualBalancingObj
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hPrices : ∀ ω t, M.piEDown ω t ≤ M.piE ω t ∧ M.piE ω t ≤ M.piEUp ω t)
    (lam : DualMultiplier N T Ω) :
    BddBelow {val : ℝ | ∃ zB : BalancingVar N T Ω,
      M.IsBalancingFeasible zB ∧ val = M.dualBalancingObj lam zB} := by
  refine ⟨(∑ ω : Fin Ω, ∑ t : Fin T,
      -(M.prob ω * (|M.piE ω t| *
        ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|)))) +
      ∑ n : Fin N, ∑ ω : Fin Ω, ∑ t : Fin T,
        -(|M.prob ω * lam.barP n ω t| * |M.pHMax n ω t|), ?_⟩
  rintro val ⟨zB, hzB, rfl⟩
  rw [isBalancingFeasible_def] at hzB
  rcases hzB with ⟨hP, hBal, _⟩
  simp only [satisfiesPowerLimits_def] at hP
  simp only [satisfiesPowerBalance_def] at hBal
  unfold dualBalancingObj
  refine add_le_add ?_ ?_
  · rw [objective_def]
    refine Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    obtain ⟨hEq, hUp0, hDown0⟩ := hBal ω t
    have hUp : M.piE ω t * zB.deltaUp ω t ≤ M.piEUp ω t * zB.deltaUp ω t :=
      mul_le_mul_of_nonneg_right (hPrices ω t).2 hUp0
    have hDown : M.piEDown ω t * zB.deltaDown ω t ≤ M.piE ω t * zB.deltaDown ω t :=
      mul_le_mul_of_nonneg_right (hPrices ω t).1 hDown0
    have heEq : zB.e ω t =
        (∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t) * M.dt -
          zB.deltaDown ω t + zB.deltaUp ω t := by linarith
    have hSumAbs :
        |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t| ≤
          ∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t| := by
      have h1 : |∑ n : Fin N, zB.pHBar n ω t| ≤ ∑ n : Fin N, |M.pHMax n ω t| := by
        calc
          |∑ n : Fin N, zB.pHBar n ω t| = ∑ n : Fin N, zB.pHBar n ω t :=
            abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ (hP n ω t).1)
          _ ≤ ∑ n : Fin N, M.pHMax n ω t := Finset.sum_le_sum fun n _ ↦ (hP n ω t).2
          _ ≤ ∑ n : Fin N, |M.pHMax n ω t| := Finset.sum_le_sum fun n _ ↦ le_abs_self _
      calc
        |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t|
            ≤ |∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t| + |M.pSolar ω t| := abs_add_le _ _
        _ ≤ |∑ n : Fin N, zB.pHBar n ω t| + |M.pWind ω t| + |M.pSolar ω t| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t| := by linarith
    have hProdAbs :
        M.piE ω t * ((∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t) * M.dt) ≤
          |M.piE ω t| *
            ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|) := by
      calc
        M.piE ω t * ((∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t) * M.dt)
            ≤ |M.piE ω t * ((∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t) * M.dt)| :=
          le_abs_self _
        _ = |M.piE ω t| *
              (|∑ n : Fin N, zB.pHBar n ω t + M.pWind ω t + M.pSolar ω t| * |M.dt|) := by
          rw [abs_mul, abs_mul]
        _ ≤ |M.piE ω t| *
              ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hSumAbs (abs_nonneg M.dt)) (abs_nonneg _)
    have hTermGe :
        -(|M.piE ω t| *
            ((∑ n : Fin N, |M.pHMax n ω t| + |M.pWind ω t| + |M.pSolar ω t|) * |M.dt|)) ≤
          M.piEUp ω t * zB.deltaUp ω t - M.piEDown ω t * zB.deltaDown ω t -
            M.piE ω t * zB.e ω t := by
      rw [heEq]
      linarith
    have hMul := mul_le_mul_of_nonneg_left hTermGe (hProb ω)
    linarith
  · refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    have hAbsP : |zB.pHBar n ω t| ≤ |M.pHMax n ω t| := by
      rw [abs_of_nonneg (hP n ω t).1]
      exact (hP n ω t).2.trans (le_abs_self _)
    have hNeg : -(|M.prob ω * lam.barP n ω t| * |M.pHMax n ω t|) ≤
        (M.prob ω * lam.barP n ω t) * zB.pHBar n ω t := by
      have h1 : -(|M.prob ω * lam.barP n ω t| * |zB.pHBar n ω t|) ≤
          (M.prob ω * lam.barP n ω t) * zB.pHBar n ω t := by
        rw [← abs_mul]
        exact neg_abs_le _
      have h2 : |M.prob ω * lam.barP n ω t| * |zB.pHBar n ω t| ≤
          |M.prob ω * lam.barP n ω t| * |M.pHMax n ω t| :=
        mul_le_mul_of_nonneg_left hAbsP (abs_nonneg _)
      linarith
    linarith

private lemma sum_shift_succ (N : ℕ) [NeZero N] (g : ℕ → ℝ) :
    (∑ n : Fin N, if 0 < n.val then g (n.val - 1) else 0) =
      ∑ n : Fin N, if n.val + 1 < N then g n.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if 0 < m then g (m - 1) else 0),
    Fin.sum_univ_eq_sum_range (fun m ↦ if m + 1 < N then g m else 0)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  subst hm
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.lt_irrefl, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hi1 : i + 1 < m + 1 := Nat.succ_lt_succ him
  simp [hi1]

private lemma sum_shift_mul {N : ℕ} [NeZero N] (f q : Fin N → ℝ) :
    (∑ n : Fin N,
      if _hn : 0 < n.val then
        f n * q ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
      else 0) =
    ∑ n : Fin N, if h : n.val + 1 < N then f ⟨n.val + 1, h⟩ * q n else 0 := by
  let g : ℕ → ℝ := fun m ↦
    if h : m + 1 < N then f ⟨m + 1, h⟩ * q ⟨m, Nat.lt_of_succ_lt h⟩ else 0
  have hL :
      (∑ n : Fin N,
        if _hn : 0 < n.val then
          f n * q ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩
        else 0) = ∑ n : Fin N, if 0 < n.val then g (n.val - 1) else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hn
    · have hk : n.val - 1 + 1 < N := by have := n.isLt; omega
      simp only [g, hk, ↓reduceDIte]
      have hnEq : (⟨n.val - 1 + 1, hk⟩ : Fin N) = n := Fin.ext (Nat.sub_add_cancel hn)
      rw [hnEq]
    · rfl
  have hR :
      (∑ n : Fin N, if h : n.val + 1 < N then f ⟨n.val + 1, h⟩ * q n else 0) =
        ∑ n : Fin N, if n.val + 1 < N then g n.val else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [g]
    split_ifs <;> rfl
  rw [hL, hR]
  exact sum_shift_succ N g

private lemma sum_zero_of_last_zero {N : ℕ} [NeZero N] (a : Fin N → ℝ) (q : Fin N → ℝ)
    (hLast : a ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = 0) :
    (∑ n : Fin N, a n * q n) =
      ∑ n : Fin N, if _h : n.val + 1 < N then a n * q n else 0 := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with h
  · rfl
  · have hnLt := n.isLt
    have hEq : n = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
      ext; dsimp only; omega
    rw [hEq, hLast, zero_mul]

private lemma ereal_coe_mul_le_of_nonneg {p : ℝ} (hp : 0 ≤ p) {x : EReal} {r : ℝ}
    (hx : x ≤ (r : EReal)) : (p : EReal) * x ≤ ((p * r : ℝ) : EReal) := by
  rcases hp.eq_or_lt with rfl | hpPos
  · simp
  · induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos hpPos]; exact bot_le
    | coe x =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; rw [EReal.coe_le_coe_iff] at hx
      exact mul_le_mul_of_nonneg_left hx hp
    | top => exact absurd hx (not_le_of_gt (EReal.coe_lt_top r))

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) :=
  map_sum Real.toERealAddHom f s

private lemma ereal_coe_mul_ne_bot {p : ℝ} (hp : 0 ≤ p) {x : EReal} (hx : x ≠ ⊥) :
    (p : EReal) * x ≠ ⊥ := by
  rw [ne_eq, EReal.mul_eq_bot]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact EReal.coe_ne_bot p h
  · exact hx h
  · exact EReal.coe_ne_top p h
  · exact not_lt_of_ge (EReal.coe_nonneg.mpr hp) h

private lemma ereal_coe_mul_ne_top {p : ℝ} (hp : 0 ≤ p) {x : EReal} (hx : x ≠ ⊤) :
    (p : EReal) * x ≠ ⊤ := by
  rw [ne_eq, EReal.mul_eq_top]
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
  · exact EReal.coe_ne_bot p h
  · exact not_lt_of_ge (EReal.coe_nonneg.mpr hp) h
  · exact EReal.coe_ne_top p h
  · exact hx h

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ :=
  Finset.sum_induction f (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
    EReal.zero_ne_bot hf

private lemma ereal_sum_ne_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ :=
  Finset.sum_induction f (· ≠ ⊤) (fun _ _ ha hb ↦ EReal.add_ne_top ha hb)
    EReal.zero_ne_top hf

/-- When `\Xi` is nonempty, `D^B(\boldsymbol{\lambda}) < \top`. -/
theorem dualBalancingSubVal_ne_top_of_nonempty
    (hFeasB : ∃ zB : BalancingVar N T Ω, M.IsBalancingFeasible zB) (lam : DualMultiplier N T Ω) :
    M.dualBalancingSubVal lam ≠ ⊤ := by
  obtain ⟨zB, hzB⟩ := hFeasB
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨zB, hzB, rfl⟩)

/-- When `dualBalancingObj` is bounded below on `\Xi`, `D^B(\boldsymbol{\lambda}) > \bot`. -/
theorem dualBalancingSubVal_ne_bot_of_bddBelow {lam : DualMultiplier N T Ω}
    (hBddB : BddBelow {val : ℝ | ∃ zB : BalancingVar N T Ω,
      M.IsBalancingFeasible zB ∧ val = M.dualBalancingObj lam zB}) :
    M.dualBalancingSubVal lam ≠ ⊥ := by
  obtain ⟨b, hb⟩ := hBddB
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot b)
    (le_sInf fun v ⟨zB, hzB, hv⟩ ↦ hv ▸ EReal.coe_le_coe (hb ⟨zB, hzB, rfl⟩))

/-- When `\Gamma_{n,\omega}` is nonempty,
`D^H_{n,\omega}(\boldsymbol{\lambda}_{n,\omega}) < \top`. -/
theorem dualHydroSubVal_ne_top_of_nonempty [NeZero T] {n : Fin N} {ω : Fin Ω}
    (hFeasH : ∃ zH : HydroSubVar T (sOc n), M.IsHydroSubFeasible n ω zH)
    (lam : DualMultiplier N T Ω) :
    M.dualHydroSubVal lam n ω ≠ ⊤ := by
  obtain ⟨zH, hzH⟩ := hFeasH
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨zH, hzH, rfl⟩)

/-- When `dualHydroSubObj` is bounded below on `\Gamma_{n,\omega}`,
`D^H_{n,\omega}(\boldsymbol{\lambda}_{n,\omega}) > \bot`. -/
theorem dualHydroSubVal_ne_bot_of_bddBelow [NeZero T] {n : Fin N} {ω : Fin Ω}
    {lam : DualMultiplier N T Ω}
    (hBddH : BddBelow {val : ℝ | ∃ zH : HydroSubVar T (sOc n),
      M.IsHydroSubFeasible n ω zH ∧ val = dualHydroSubObj lam n ω zH}) :
    M.dualHydroSubVal lam n ω ≠ ⊥ := by
  obtain ⟨b, hb⟩ := hBddH
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot b)
    (le_sInf fun v ⟨zH, hzH, hv⟩ ↦ hv ▸ EReal.coe_le_coe (hb ⟨zH, hzH, rfl⟩))

/-- When the centralized MILP is feasible and probabilities are nonnegative,
`D(\boldsymbol{\lambda}) < \top`. -/
theorem dualLowerBound_ne_top_of_nonempty [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    (lam : DualMultiplier N T Ω) : M.dualLowerBound lam ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hFeas
  have hd := hz.toDecomposed
  rw [isDecomposedFeasible_def] at hd
  rw [dualLowerBound_def]
  exact EReal.add_ne_top (M.dualBalancingSubVal_ne_top_of_nonempty ⟨_, hd.1⟩ lam)
    (ereal_sum_ne_top _ fun n _ ↦ ereal_sum_ne_top _ fun ω _ ↦
      ereal_coe_mul_ne_top (hProb ω) (M.dualHydroSubVal_ne_top_of_nonempty ⟨_, hd.2.1 n ω⟩ lam))

/-- When `dualBalancingObj` and all `dualHydroSubObj` are bounded below and probabilities are
nonnegative, `D(\boldsymbol{\lambda}) > \bot`. -/
theorem dualLowerBound_ne_bot_of_bddBelow [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω) {lam : DualMultiplier N T Ω}
    (hBddB : BddBelow {val : ℝ | ∃ zB : BalancingVar N T Ω,
      M.IsBalancingFeasible zB ∧ val = M.dualBalancingObj lam zB})
    (hBddH : ∀ n ω, BddBelow {val : ℝ | ∃ zH : HydroSubVar T (sOc n),
      M.IsHydroSubFeasible n ω zH ∧ val = dualHydroSubObj lam n ω zH}) :
    M.dualLowerBound lam ≠ ⊥ := by
  rw [dualLowerBound_def, EReal.add_ne_bot_iff]
  exact ⟨M.dualBalancingSubVal_ne_bot_of_bddBelow hBddB,
    ereal_sum_ne_bot _ fun n _ ↦ ereal_sum_ne_bot _ fun ω _ ↦
      ereal_coe_mul_ne_bot (hProb ω) (M.dualHydroSubVal_ne_bot_of_bddBelow (hBddH n ω))⟩

/-- Telescoping upper bound on `D(\boldsymbol{\lambda})` evaluated at any centralized-feasible
schedule `z` under nonnegative probabilities and cascade-boundary-zero multipliers. -/
theorem dualLowerBound_le_objective_add_residual [NeZero N] [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    {lam : DualMultiplier N T Ω}
    (hLast : ∀ ω t, lam.barTr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0 ∧
      lam.barBr ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ω t = 0)
    {z : CentralizedVar N T Ω sOc} (hz : M.IsCentralizedFeasible z) :
    M.dualLowerBound lam ≤ ((M.objective z.e z.deltaUp z.deltaDown +
      ∑ ω : Fin Ω, M.prob ω * ∑ t : Fin T,
        ((∑ n : Fin N, (lam.barP n ω t + lam.tildeP n ω t) * z.pH n ω t) +
         (∑ n : Fin N, if h : n.val + 1 < N then
            (lam.barTr n ω t + lam.tildeTrUp ⟨n.val + 1, h⟩ ω t) * z.qTr n ω t +
            (lam.barBr n ω t + lam.tildeBrUp ⟨n.val + 1, h⟩ ω t) * z.qBr n ω t
          else 0)) : ℝ) : EReal) := by
  have hd := hz.toDecomposed
  rw [isDecomposedFeasible_def] at hd
  set zB := (M.toDecomposed z).1
  set zH := (M.toDecomposed z).2.1
  have hBLe : M.dualBalancingSubVal lam ≤ (M.dualBalancingObj lam zB : EReal) :=
    sInf_le ⟨zB, hd.1, rfl⟩
  have hHLe : ∀ n ω, M.dualHydroSubVal lam n ω ≤ (dualHydroSubObj lam n ω (zH n ω) : EReal) :=
    fun n ω ↦ sInf_le ⟨zH n ω, hd.2.1 n ω, rfl⟩
  have hObjEq : M.objective zB.e zB.deltaUp zB.deltaDown =
      M.objective z.e z.deltaUp z.deltaDown := by
    dsimp only [zB]
    rw [toDecomposed_fst_e, toDecomposed_fst_deltaUp, toDecomposed_fst_deltaDown]
  have hSumH :
      ∑ n : Fin N, ∑ ω : Fin Ω, (M.prob ω : EReal) * M.dualHydroSubVal lam n ω ≤
        ∑ n : Fin N, ∑ ω : Fin Ω, ((M.prob ω * dualHydroSubObj lam n ω (zH n ω) : ℝ) : EReal) :=
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun ω _ ↦
      ereal_coe_mul_le_of_nonneg (hProb ω) (hHLe n ω)
  have hDualHExpr : ∀ n ω,
      dualHydroSubObj lam n ω (zH n ω) =
        ∑ t : Fin T,
          (lam.tildeP n ω t * z.pH n ω t +
           (if hn : 0 < n.val then
              lam.tildeTrUp n ω t *
                z.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t +
              lam.tildeBrUp n ω t *
                z.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
            else 0) +
           lam.barTr n ω t * z.qTr n ω t +
           lam.barBr n ω t * z.qBr n ω t) := by
    intro n ω
    rw [dualHydroSubObj_def, blockMaskMatrix_dualVec_dotProduct_local]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [zH, toDecomposed_snd_pHTilde, toDecomposed_snd_qTrTildeUp,
      toDecomposed_snd_qBrTildeUp, toDecomposed_snd_qTrBar, toDecomposed_snd_qBrBar]
    split_ifs
    · ring
    · simp only [Pi.zero_apply, mul_zero, add_zero]
  have hRHS :
      M.dualBalancingObj lam zB +
        ∑ n : Fin N, ∑ ω : Fin Ω, M.prob ω * dualHydroSubObj lam n ω (zH n ω) =
      M.objective z.e z.deltaUp z.deltaDown +
        ∑ ω : Fin Ω, M.prob ω * ∑ t : Fin T,
          ((∑ n : Fin N, (lam.barP n ω t + lam.tildeP n ω t) * z.pH n ω t) +
           (∑ n : Fin N, if h : n.val + 1 < N then
              (lam.barTr n ω t + lam.tildeTrUp ⟨n.val + 1, h⟩ ω t) * z.qTr n ω t +
              (lam.barBr n ω t + lam.tildeBrUp ⟨n.val + 1, h⟩ ω t) * z.qBr n ω t
            else 0)) := by
    rw [dualBalancingObj_def, hObjEq, add_assoc]
    congr 1
    simp_rw [hDualHExpr, Finset.mul_sum]
    have hSwap :
        (∑ n : Fin N, ∑ ω : Fin Ω, ∑ t : Fin T, M.prob ω * lam.barP n ω t * zB.pHBar n ω t) =
          ∑ ω : Fin Ω, M.prob ω * ∑ t : Fin T, ∑ n : Fin N, lam.barP n ω t * z.pH n ω t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [zB, toDecomposed_fst_pHBar]
      ring
    have hSwap2 :
        (∑ ω : Fin Ω, ∑ n : Fin N, ∑ t : Fin T,
          M.prob ω * (lam.tildeP n ω t * z.pH n ω t +
            (if hn : 0 < n.val then
              lam.tildeTrUp n ω t *
                z.qTr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t +
              lam.tildeBrUp n ω t *
                z.qBr ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ ω t
            else 0) +
            lam.barTr n ω t * z.qTr n ω t +
            lam.barBr n ω t * z.qBr n ω t)) =
          ∑ ω : Fin Ω, M.prob ω * ∑ t : Fin T,
            ((∑ n : Fin N, lam.tildeP n ω t * z.pH n ω t) +
             (∑ n : Fin N, if h : n.val + 1 < N then
                lam.tildeTrUp ⟨n.val + 1, h⟩ ω t * z.qTr n ω t else 0) +
             (∑ n : Fin N, if h : n.val + 1 < N then
                lam.tildeBrUp ⟨n.val + 1, h⟩ ω t * z.qBr n ω t else 0) +
             (∑ n : Fin N, if h : n.val + 1 < N then
                lam.barTr n ω t * z.qTr n ω t else 0) +
             (∑ n : Fin N, if h : n.val + 1 < N then
                lam.barBr n ω t * z.qBr n ω t else 0)) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sum_shift_mul (fun n ↦ lam.tildeTrUp n ω t) (fun n ↦ z.qTr n ω t),
        ← sum_shift_mul (fun n ↦ lam.tildeBrUp n ω t) (fun n ↦ z.qBr n ω t),
        ← sum_zero_of_last_zero (fun n ↦ lam.barTr n ω t) (fun n ↦ z.qTr n ω t) (hLast ω t).1,
        ← sum_zero_of_last_zero (fun n ↦ lam.barBr n ω t) (fun n ↦ z.qBr n ω t) (hLast ω t).2]
      simp only [← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    rw [hSwap, Finset.sum_comm, hSwap2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [← Finset.sum_add_distrib]
    congr 1
    ext n
    split_ifs <;> ring
  rw [dualLowerBound_def]
  calc
    M.dualBalancingSubVal lam +
        ∑ n : Fin N, ∑ ω : Fin Ω, (M.prob ω : EReal) * M.dualHydroSubVal lam n ω
        ≤ (M.dualBalancingObj lam zB : EReal) + ∑ n : Fin N, ∑ ω : Fin Ω,
            ((M.prob ω * dualHydroSubObj lam n ω (zH n ω) : ℝ) : EReal) :=
      add_le_add hBLe hSumH
    _ = ((M.dualBalancingObj lam zB + ∑ n : Fin N, ∑ ω : Fin Ω,
            M.prob ω * dualHydroSubObj lam n ω (zH n ω) : ℝ) : EReal) := by
      simp_rw [← ereal_coe_sum, ← EReal.coe_add]
    _ = _ := by rw [hRHS]

/-- Under pointwise dual balance (the condition preserved by ADMM Steps II–III),
`D(\boldsymbol{\lambda}) \le J^\star` in `EReal`, unconditionally without boundedness-below
assumptions on the dual subproblems. -/
theorem dualLowerBound_le_centralizedOptVal [NeZero N] [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    {lam : DualMultiplier N T Ω}
    (hBal : IsPointwiseDualBalanced (N := N) lam) :
    M.dualLowerBound lam ≤ (M.centralizedOptVal : EReal) := by
  have hLast := hBal.2.1
  have hP := hBal.2.2.1
  have hHyd := hBal.2.2.2
  have hLeAll : ∀ val ∈ {val : ℝ | ∃ z : CentralizedVar N T Ω sOc,
      M.IsCentralizedFeasible z ∧ val = M.objective z.e z.deltaUp z.deltaDown},
      M.dualLowerBound lam ≤ (val : EReal) := by
    rintro val ⟨z, hz, rfl⟩
    have hLe := M.dualLowerBound_le_objective_add_residual hProb hLast hz
    have hZero :
        ∑ ω : Fin Ω, M.prob ω * ∑ t : Fin T,
          ((∑ n : Fin N, (lam.barP n ω t + lam.tildeP n ω t) * z.pH n ω t) +
           (∑ n : Fin N, if h : n.val + 1 < N then
              (lam.barTr n ω t + lam.tildeTrUp ⟨n.val + 1, h⟩ ω t) * z.qTr n ω t +
              (lam.barBr n ω t + lam.tildeBrUp ⟨n.val + 1, h⟩ ω t) * z.qBr n ω t
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun ω _ ↦ mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have h1 : ∑ n : Fin N, (lam.barP n ω t + lam.tildeP n ω t) * z.pH n ω t = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [hP n ω t, zero_mul]
      have h2 : ∑ n : Fin N, (if h : n.val + 1 < N then
            (lam.barTr n ω t + lam.tildeTrUp ⟨n.val + 1, h⟩ ω t) * z.qTr n ω t +
            (lam.barBr n ω t + lam.tildeBrUp ⟨n.val + 1, h⟩ ω t) * z.qBr n ω t
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        split_ifs with h
        · have ⟨htr, hbr⟩ := hHyd n.val h ω t
          have hn : (⟨n.val, Nat.lt_of_le_of_lt (Nat.le_succ _) h⟩ : Fin N) = n := Fin.ext rfl
          rw [hn] at htr hbr
          rw [htr, hbr, zero_mul, zero_mul, add_zero]
        · rfl
      rw [h1, h2, add_zero]
    simpa [hZero] using hLe
  cases hD : M.dualLowerBound lam with
  | bot => exact bot_le
  | top =>
    obtain ⟨z, hz⟩ := hFeas
    have hTop := hLeAll _ ⟨z, hz, rfl⟩
    rw [hD] at hTop
    exact absurd hTop (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff, centralizedOptVal_def]
    refine le_csInf ?_ ?_
    · obtain ⟨z, hz⟩ := hFeas
      exact ⟨M.objective z.e z.deltaUp z.deltaDown, z, hz, rfl⟩
    · intro val hval
      have h := hLeAll val hval
      rw [hD, EReal.coe_le_coe_iff] at h
      exact h

/-- Real-valued bridge when `D(\boldsymbol{\lambda})` is finite (`≠ ⊥`):
`(M.dualLowerBound lam).toReal ≤ M.centralizedOptVal`. -/
theorem dualLowerBound_toReal_le_centralizedOptVal [NeZero N] [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    {lam : DualMultiplier N T Ω}
    (hBal : IsPointwiseDualBalanced (N := N) lam)
    (hNeBot : M.dualLowerBound lam ≠ ⊥) :
    (M.dualLowerBound lam).toReal ≤ M.centralizedOptVal := by
  have hLe := M.dualLowerBound_le_centralizedOptVal hProb hFeas hBal
  simpa using EReal.toReal_le_toReal hLe hNeBot (EReal.coe_ne_top _)

/-- Corollary for ADMM trajectories: if the initial dual multipliers satisfy
`IsPointwiseDualBalanced`, then every ADMM iterate `lam k` yields a valid extended-real lower
bound `D(\boldsymbol{\lambda}^k) \le J^\star` unconditionally. -/
theorem dualLowerBound_le_centralizedOptVal_of_admm [NeZero N] [NeZero T]
    (hProb : ∀ ω, 0 ≤ M.prob ω)
    (hFeas : ∃ z : CentralizedVar N T Ω sOc, M.IsCentralizedFeasible z)
    {ρ : ℕ → ℝ} {zB : ℕ → BalancingVar N T Ω}
    {zH : ℕ → ∀ n : Fin N, Fin Ω → HydroSubVar T (sOc n)}
    {zG : ℕ → GlobalCouplingVar N T Ω} {lam : ℕ → DualMultiplier N T Ω}
    (hTraj : M.IsAdmmTrajectory ρ zB zH zG lam)
    (hInit : IsPointwiseDualBalanced (N := N) (lam 0)) (k : ℕ) :
    M.dualLowerBound (lam k) ≤ (M.centralizedOptVal : EReal) :=
  M.dualLowerBound_le_centralizedOptVal hProb hFeas
    (CascadeVPP.IsAdmmTrajectory.isPointwiseDualBalanced M hTraj hInit k)

/-- Single-plant, single-scenario specialization (`N = 1`, `\Omega = 1`): when `P_0 > 0`, the
global probability-weighted sum conditions imply pointwise dual balance and hence
`D(\boldsymbol{\lambda}) \le J^\star`. -/
theorem dualLowerBound_le_centralizedOptVal_one_plant_one_scenario {T : ℕ} [NeZero T]
    {sOc : Fin 1 → ℕ} (M1 : CascadeVPP 1 T 1 sOc)
    (hProb0 : 0 < M1.prob 0)
    (hFeas : ∃ z : CentralizedVar 1 T 1 sOc, M1.IsCentralizedFeasible z)
    {lam : DualMultiplier 1 T 1}
    (hSum : M1.SatisfiesPaperDualSumCondition lam) :
    M1.dualLowerBound lam ≤ (M1.centralizedOptVal : EReal) := by
  have hBal : IsPointwiseDualBalanced (N := 1) lam := by
    rcases hSum with ⟨h0, hLast, hP, _, _⟩
    refine ⟨h0, hLast, ?_, ?_⟩
    · intro n ω t
      fin_cases n
      fin_cases ω
      have hPt := hP t
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hPt
      exact (mul_eq_zero.mp hPt).resolve_left hProb0.ne'
    · intro k hk
      omega
  exact M1.dualLowerBound_le_centralizedOptVal (fun ω ↦ by fin_cases ω; exact hProb0.le)
    hFeas hBal

end CascadeVPP

/-- Concrete well-posed counterexample showing that the global probability-weighted sum
conditions alone do not imply `D(\boldsymbol{\lambda}) \le J^\star` (`N = 1`, `T = 1`,
`\Omega = 2`). -/
private noncomputable def prop1CounterexampleModel : CascadeVPP 1 1 2 (fun _ ↦ 1) where
  sOcPos := fun _ ↦ Nat.one_pos
  gravity := 10
  waterDensity := 1000
  etaTr := fun _ ↦ 0.8
  hMin := fun _ ↦ 5
  hMax := fun _ ↦ 5
  pHMax := fun _ _ _ ↦ 25
  qBrMin := fun _ ↦ 0
  qTrMin := fun _ ↦ 0
  qTrMax := fun _ ↦ 1000
  dqTrMax := fun _ ↦ 1000
  zFblInit := fun _ ↦ 5
  zTlr := fun _ ↦ 0
  qInSeg := fun _ i ↦ if i.val = 0 then 0 else 1000
  zFblSegMin := fun _ _ ↦ 4; zFblSegMax := fun _ _ ↦ 6
  surfArea := fun _ _ _ ↦ 1; dt := 1; prob := fun _ ↦ 1 / 2
  qExt := fun _ ω _ ↦ if ω.val = 0 then 500 else 100
  pWind := fun _ _ ↦ 0; pSolar := fun _ _ ↦ 0
  piE := fun _ _ ↦ 50; piEUp := fun _ _ ↦ 60; piEDown := fun _ _ ↦ 40
  tauBr := fun _ ↦ 0; tauTr := fun _ ↦ 0
  qTrInit := fun _ _ ↦ 0; qBrPre := fun _ _ _ ↦ 0; qTrPre := fun _ _ _ ↦ 0
  mOc := 2000; mBr := 1000

private def prop1CounterexampleDual : DualMultiplier 1 1 2 where
  tildeTrUp := 0; tildeBrUp := 0; barTr := 0; barBr := 0
  tildeP := fun _ ω _ ↦ if ω.val = 0 then 200 else -200; barP := 0

private def prop1CounterexampleSchedule : CentralizedVar 1 1 2 (fun _ ↦ 1) where
  e := fun ω _ ↦ if ω.val = 0 then 20 else 4
  deltaUp := fun _ _ ↦ 0; deltaDown := fun _ _ ↦ 0
  qTr := fun _ ω _ ↦ if ω.val = 0 then 500 else 100
  qBr := fun _ _ _ ↦ 0; zFbl := fun _ _ _ ↦ 5
  pH := fun _ ω _ ↦ if ω.val = 0 then 20 else 4
  bBr := fun _ _ _ ↦ 0; bOc := fun _ _ _ _ ↦ 1

private theorem prop1CounterexampleModel_isWellPosed :
    prop1CounterexampleModel.IsWellPosed := by
  refine
    { gravity_pos := ?_, waterDensity_pos := ?_, etaTr_pos := fun _ ↦ ?_, dt_pos := ?_,
      surfArea_pos := fun _ _ _ ↦ ?_, prob_nonneg := fun _ ↦ ?_, sum_prob_eq_one := ?_,
      qTrBounds_le := fun _ ↦ ?_, hBounds_le := fun _ ↦ ?_, pHMax_nonneg := fun _ _ _ ↦ ?_,
      qBrMin_nonneg := fun _ ↦ ?_, dqTrMax_nonneg := fun _ ↦ ?_,
      qInSeg_mono := fun _ i ↦ by fin_cases i; norm_num [prop1CounterexampleModel],
      qInSeg_zero_nonneg := fun _ ↦ ?_, zFblSeg_le := fun _ _ ↦ ?_,
      maxZFblMax_pos := fun n ↦ by
        obtain rfl : n = 0 := Fin.eq_zero n
        rw [CascadeVPP.maxZFblMax_def]; simp [prop1CounterexampleModel],
      mOc_pos := ?_, mBr_nonneg := ?_ } <;>
    norm_num [prop1CounterexampleModel, Fin.sum_univ_two]

private lemma prop1Counterexample_powerCoeff :
    prop1CounterexampleModel.powerCoeff 0 = 0.008 := by
  rw [CascadeVPP.powerCoeff_def]; simp [prop1CounterexampleModel]; norm_num

private lemma prop1CounterexampleSchedule_isCentralizedFeasible :
    prop1CounterexampleModel.IsCentralizedFeasible prop1CounterexampleSchedule := by
  have hc := prop1Counterexample_powerCoeff
  have hMax : prop1CounterexampleModel.maxZFblMax 0 = 6 := by
    rw [CascadeVPP.maxZFblMax_def]; simp [prop1CounterexampleModel]
  rw [CascadeVPP.isCentralizedFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ω; obtain rfl : n = 0 := Fin.eq_zero n
    rw [CascadeVPP.satisfiesForebayDynamics_def]
    fin_cases ω <;> exact ⟨fun t ↦ by
        obtain rfl : t = 0 := Fin.eq_zero t
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel, CascadeVPP.inflow_def],
      by simp [prop1CounterexampleSchedule, prop1CounterexampleModel]⟩
  · intro n ω; obtain rfl : n = 0 := Fin.eq_zero n
    rw [CascadeVPP.satisfiesRampLimit_def]; intro t; obtain rfl : t = 0 := Fin.eq_zero t
    fin_cases ω <;> (simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num)
  · intro n ω t; obtain rfl : n = 0 := Fin.eq_zero n; obtain rfl : t = 0 := Fin.eq_zero t
    rw [CascadeVPP.satisfiesOperationalCurve_def]
    fin_cases ω <;> refine ⟨fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel, CascadeVPP.inflow_def],
      fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel, CascadeVPP.inflow_def]
        norm_num,
      by simp [prop1CounterexampleSchedule],
      by simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num,
      by simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num⟩
  · intro n ω t; obtain rfl : n = 0 := Fin.eq_zero n; obtain rfl : t = 0 := Fin.eq_zero t
    fin_cases ω <;>
      · rw [CascadeVPP.satisfiesBarrageSafety_def]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hMax]
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num
  · intro n ω t; obtain rfl : n = 0 := Fin.eq_zero n; obtain rfl : t = 0 := Fin.eq_zero t
    fin_cases ω <;>
      · rw [CascadeVPP.satisfiesTurbineBounds_def]
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num
  · intro n ω t; obtain rfl : n = 0 := Fin.eq_zero n; obtain rfl : t = 0 := Fin.eq_zero t
    fin_cases ω <;>
      · rw [CascadeVPP.satisfiesMcCormickHydro_def, CascadeVPP.head_def, hc]
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num
  · intro n ω t; obtain rfl : n = 0 := Fin.eq_zero n; obtain rfl : t = 0 := Fin.eq_zero t
    fin_cases ω <;>
      · rw [CascadeVPP.satisfiesPowerLimits_def]
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel]; norm_num
  · intro n ω t; obtain rfl : n = 0 := Fin.eq_zero n; obtain rfl : t = 0 := Fin.eq_zero t
    exact ⟨Optimization.isBinary_zero,
      fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact Optimization.isBinary_one⟩
  · intro ω t; obtain rfl : t = 0 := Fin.eq_zero t
    fin_cases ω <;>
      · rw [CascadeVPP.satisfiesPowerBalance_def]
        simp [prop1CounterexampleSchedule, prop1CounterexampleModel]
  · intro t; obtain rfl : t = 0 := Fin.eq_zero t
    rw [CascadeVPP.satisfiesBiddingCurveMonotonicity_def]; intro ω ω' _
    fin_cases ω <;> fin_cases ω' <;> simp [prop1CounterexampleModel, prop1CounterexampleSchedule]

/-- Disproof of the unrefined global-sum bound: there exists a well-posed `CascadeVPP` instance
with nonempty centralized feasible set and dual multipliers satisfying
`SatisfiesPaperDualSumCondition` such that `D(\boldsymbol{\lambda})` is finite and strictly
exceeds `J^\star`. -/
theorem exists_counterexample_paper_prop1 :
    ∃ (M : CascadeVPP 1 1 2 (fun _ ↦ 1)) (lam : DualMultiplier 1 1 2),
      M.IsWellPosed ∧
      (∃ z : CentralizedVar 1 1 2 (fun _ ↦ 1), M.IsCentralizedFeasible z) ∧
      M.SatisfiesPaperDualSumCondition lam ∧ M.dualLowerBound lam ≠ ⊤ ∧
      (M.centralizedOptVal : EReal) < M.dualLowerBound lam := by
  refine ⟨prop1CounterexampleModel, prop1CounterexampleDual, prop1CounterexampleModel_isWellPosed,
    ⟨prop1CounterexampleSchedule, prop1CounterexampleSchedule_isCentralizedFeasible⟩, ?_, ?_⟩
  · refine ⟨fun ω t ↦ ⟨rfl, rfl⟩, fun ω t ↦ ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro t; obtain rfl : t = 0 := Fin.eq_zero t
      simp [prop1CounterexampleModel, prop1CounterexampleDual, Fin.sum_univ_two]
    · intro t; obtain rfl : t = 0 := Fin.eq_zero t
      simp [prop1CounterexampleModel, prop1CounterexampleDual]
    · intro t; obtain rfl : t = 0 := Fin.eq_zero t
      simp [prop1CounterexampleModel, prop1CounterexampleDual]
  · have hc := prop1Counterexample_powerCoeff
    have hBddCen := prop1CounterexampleModel.bddBelow_centralizedObj
      prop1CounterexampleModel_isWellPosed.prob_nonneg
      (fun ω t ↦ by simp [prop1CounterexampleModel]; norm_num)
    have hFeasSched := prop1CounterexampleSchedule_isCentralizedFeasible
    have hCenLe : prop1CounterexampleModel.centralizedOptVal ≤ -600 := by
      have hObjVal : prop1CounterexampleModel.objective prop1CounterexampleSchedule.e
          prop1CounterexampleSchedule.deltaUp prop1CounterexampleSchedule.deltaDown = -600 := by
        simp [CascadeVPP.objective_def, prop1CounterexampleSchedule, prop1CounterexampleModel,
          Fin.sum_univ_two]; norm_num
      rw [CascadeVPP.centralizedOptVal_def]
      exact (csInf_le hBddCen ⟨prop1CounterexampleSchedule, hFeasSched, rfl⟩).trans_eq hObjVal
    have hDBGe : ((-1250 : ℝ) : EReal) ≤
        prop1CounterexampleModel.dualBalancingSubVal prop1CounterexampleDual := by
      refine le_sInf fun v ⟨zB, hzB, hv⟩ ↦ ?_
      rw [CascadeVPP.isBalancingFeasible_def] at hzB
      rcases hzB with ⟨hP, hBal, _⟩
      simp only [CascadeVPP.satisfiesPowerBalance_def,
        CascadeVPP.satisfiesPowerLimits_def] at hBal hP
      rw [hv, EReal.coe_le_coe_iff]
      simp only [CascadeVPP.dualBalancingObj, prop1CounterexampleDual, Pi.zero_apply, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, CascadeVPP.objective_def, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have ⟨hEq0, hUp0, hDn0⟩ := hBal 0 0; have ⟨hEq1, hUp1, hDn1⟩ := hBal 1 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        prop1CounterexampleModel, add_zero, mul_one] at hEq0 hEq1 ⊢
      have hp0 := hP 0 0 0; have hp1 := hP 0 1 0
      simp only [prop1CounterexampleModel] at hp0 hp1; linarith
    have hHydroEq : ∀ (ω : Fin 2) (zH : HydroSubVar 1 1),
        prop1CounterexampleModel.IsHydroSubFeasible 0 ω zH →
          zH.pHTilde 0 = if ω.val = 0 then 20 else 4 := by
      intro ω zH hzH
      rw [CascadeVPP.isHydroSubFeasible_def, CascadeVPP.satisfiesLocalHydroPlant_def] at hzH
      rcases hzH with ⟨_hHead, hDyn, _, hStep⟩
      rw [CascadeVPP.satisfiesForebayDynamics_def] at hDyn
      rcases hStep 0 with ⟨hOc, hBr, _, hMc, _, hbBr, _⟩
      rw [CascadeVPP.satisfiesOperationalCurve_def] at hOc
      rw [CascadeVPP.satisfiesMcCormickHydro_def] at hMc
      have hzFbl : zH.zFbl 0 = 5 := by simpa [prop1CounterexampleModel] using hDyn.2
      have hBrZero := prop1CounterexampleModel.qBr_eq_zero_of_lt_zFblMax
        (prop1CounterexampleModel_isWellPosed.maxZFblMax_pos 0) hbBr hBr (by
          rcases hOc with ⟨_, _, hSum, _, hZHi⟩
          have hSumZ : ∑ i : Fin 1, prop1CounterexampleModel.zFblSegMax 0 i * zH.bOc 0 i = 6 := by
            simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
              Finset.sum_singleton] at hSum ⊢
            simp [prop1CounterexampleModel, hSum]
          linarith)
      have hInflow : prop1CounterexampleModel.localInflow (fun _ ↦ zH.qBrTildeUp)
          (fun _ ↦ zH.qTrTildeUp) 0 ω 0 = if ω.val = 0 then 500 else 100 := by
        simp [CascadeVPP.localInflow_def, prop1CounterexampleModel]
      have hDyn0 := hDyn.1 0
      rw [hInflow, hBrZero.2, hzFbl] at hDyn0
      simp only [Fin.val_zero, ↓reduceDIte, prop1CounterexampleModel, zero_add, mul_one,
        div_one] at hDyn0
      have hqTrEq : zH.qTrBar 0 = if ω.val = 0 then 500 else 100 := by linarith
      rcases hMc with ⟨hMc1, _, _, hMc4⟩
      rw [hzFbl, hc, hqTrEq] at hMc1 hMc4
      simp only [prop1CounterexampleModel] at hMc1 hMc4
      fin_cases ω <;> norm_num at hMc1 hMc4 ⊢ <;> linarith
    have hDH0 : ((4000 : ℝ) : EReal) ≤
        prop1CounterexampleModel.dualHydroSubVal prop1CounterexampleDual 0 0 := by
      refine le_sInf fun v ⟨zH, hzH, hv⟩ ↦ ?_
      rw [hv, EReal.coe_le_coe_iff, CascadeVPP.dualHydroSubObj_def,
        blockMaskMatrix_dualVec_dotProduct_local]
      simp [prop1CounterexampleDual, hHydroEq 0 zH hzH]; norm_num
    have hDH1 : ((-800 : ℝ) : EReal) ≤
        prop1CounterexampleModel.dualHydroSubVal prop1CounterexampleDual 0 1 := by
      refine le_sInf fun v ⟨zH, hzH, hv⟩ ↦ ?_
      rw [hv, EReal.coe_le_coe_iff, CascadeVPP.dualHydroSubObj_def,
        blockMaskMatrix_dualVec_dotProduct_local]
      simp [prop1CounterexampleDual, hHydroEq 1 zH hzH]; norm_num
    have hMulLe : ∀ {p r : ℝ}, 0 < p → ∀ {x : EReal}, (r : EReal) ≤ x →
        ((p * r : ℝ) : EReal) ≤ (p : EReal) * x := by
      intro p r hp x hx
      induction x with
      | bot => exact absurd hx (not_le_of_gt (EReal.bot_lt_coe r))
      | coe x =>
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; rw [EReal.coe_le_coe_iff] at hx
        exact mul_le_mul_of_nonneg_left hx hp.le
      | top => rw [EReal.coe_mul_top_of_pos hp]; exact le_top
    have hDualGe : ((350 : ℝ) : EReal) ≤
        prop1CounterexampleModel.dualLowerBound prop1CounterexampleDual := by
      rw [CascadeVPP.dualLowerBound_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Fin.sum_univ_two]
      have hProb0 : prop1CounterexampleModel.prob 0 = 1 / 2 := rfl
      have hProb1 : prop1CounterexampleModel.prob 1 = 1 / 2 := rfl
      rw [hProb0, hProb1]
      have hSum := add_le_add hDBGe (add_le_add (hMulLe (show (0 : ℝ) < 1 / 2 by norm_num) hDH0)
        (hMulLe (show (0 : ℝ) < 1 / 2 by norm_num) hDH1))
      have hNum : ((-1250 : ℝ) : EReal) + (((1 / 2 * 4000 : ℝ) : EReal) +
          ((1 / 2 * -800 : ℝ) : EReal)) = ((350 : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num
      exact hNum ▸ hSum
    refine ⟨prop1CounterexampleModel.dualLowerBound_ne_top_of_nonempty
        prop1CounterexampleModel_isWellPosed.prob_nonneg
        ⟨prop1CounterexampleSchedule, hFeasSched⟩ prop1CounterexampleDual, ?_⟩
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hDualGe

end DualLowerBoundAndProposition1

section PerformanceGuarantee

/-- Percentage relative optimality gap `J^{gap} = 100 |J^{UB} - J^{LB}| / |J^{UB}|`. -/
noncomputable def cadmmbGap (jLB jUB : ℝ) : ℝ :=
  100 * |jUB - jLB| / |jUB|

lemma cadmmbGap_def (jLB jUB : ℝ) :
    cadmmbGap jLB jUB = 100 * |jUB - jLB| / |jUB| := by rfl

/-- CADMMB termination suboptimality guarantee: whenever valid bounds
`J^{LB} \le J^\star \le J^{UB}` satisfy `J^{UB} \ne 0` and `J^{gap} \le \epsilon^{gap}`, the
upper bound's relative distance to `J^\star` (normalized by `|J^{UB}|`) is at most
`\epsilon^{gap} / 100`. -/
theorem cadmmb_suboptimality_guarantee {jLB jStar jUB epsGap : ℝ}
    (hLB : jLB ≤ jStar) (hUB : jStar ≤ jUB) (hNe : jUB ≠ 0)
    (hTerm : cadmmbGap jLB jUB ≤ epsGap) :
    (jUB - jStar) / |jUB| ≤ epsGap / 100 := by
  have hAbsPos : 0 < |jUB| := abs_pos.mpr hNe
  have hGap1 : jUB - jStar ≤ jUB - jLB := by linarith
  have hGap2 : jUB - jLB = |jUB - jLB| := (abs_of_nonneg (by linarith)).symm
  rw [cadmmbGap_def] at hTerm
  have hMul : 100 * |jUB - jLB| ≤ epsGap * |jUB| := (div_le_iff₀ hAbsPos).mp hTerm
  rw [div_le_div_iff₀ hAbsPos (by norm_num : (0 : ℝ) < 100)]
  nlinarith

/-- Positive-profit performance guarantee: when the VPP achieves a positive net profit
(`J^\star \le J^{UB} < 0`), `cadmmbGap J^{LB} J^{UB} \le \epsilon^{gap}` also bounds the
relative suboptimality normalized by `|J^\star|`: `(J^{UB} - J^\star) / |J^\star| \le
\epsilon^{gap} / 100`. -/
theorem cadmmb_profit_suboptimality_guarantee {jLB jStar jUB epsGap : ℝ}
    (hLB : jLB ≤ jStar) (hUB : jStar ≤ jUB) (hNeg : jUB < 0)
    (hTerm : cadmmbGap jLB jUB ≤ epsGap) :
    (jUB - jStar) / |jStar| ≤ epsGap / 100 := by
  have hAbsStar : |jUB| ≤ |jStar| := by
    rw [abs_of_neg hNeg, abs_of_neg (lt_of_le_of_lt hUB hNeg)]
    linarith
  have hAbsPos : 0 < |jUB| := abs_pos.mpr hNeg.ne
  have hDiv : (jUB - jStar) / |jStar| ≤ (jUB - jStar) / |jUB| :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hUB) hAbsPos hAbsStar
  exact hDiv.trans (cadmmb_suboptimality_guarantee hLB hUB hNeg.ne hTerm)

/-- Extended-real CADMMB termination suboptimality guarantee for a finite (`≠ ⊥`) extended-real
lower bound `jLB ≤ (jStar : EReal)`. -/
theorem cadmmb_suboptimality_guarantee_ereal {jLB : EReal} {jStar jUB epsGap : ℝ}
    (hLB : jLB ≤ (jStar : EReal)) (hNeBot : jLB ≠ ⊥)
    (hUB : jStar ≤ jUB) (hNe : jUB ≠ 0)
    (hTerm : cadmmbGap jLB.toReal jUB ≤ epsGap) :
    (jUB - jStar) / |jUB| ≤ epsGap / 100 :=
  cadmmb_suboptimality_guarantee
    (by simpa using EReal.toReal_le_toReal hLB hNeBot (EReal.coe_ne_top jStar))
    hUB hNe hTerm

/-- Extended-real positive-profit CADMMB performance guarantee for a finite (`≠ ⊥`) extended-real
lower bound `jLB ≤ (jStar : EReal)`. -/
theorem cadmmb_profit_suboptimality_guarantee_ereal {jLB : EReal} {jStar jUB epsGap : ℝ}
    (hLB : jLB ≤ (jStar : EReal)) (hNeBot : jLB ≠ ⊥)
    (hUB : jStar ≤ jUB) (hNeg : jUB < 0)
    (hTerm : cadmmbGap jLB.toReal jUB ≤ epsGap) :
    (jUB - jStar) / |jStar| ≤ epsGap / 100 :=
  cadmmb_profit_suboptimality_guarantee
    (by simpa using EReal.toReal_le_toReal hLB hNeBot (EReal.coe_ne_top jStar))
    hUB hNeg hTerm

end PerformanceGuarantee

end Papers.arxiv_2511_05418
