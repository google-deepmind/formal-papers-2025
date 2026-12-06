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

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2508_05863.CompactModelDefs

import Mathlib.Tactic.Positivity

/-!
# Compact Operational Matrices, Right-Hand Sides, and Cost Vector for BFEP

Defines the linking and route-separable constraint matrices, right-hand side vectors, negated
inequality-form system, and linear objective cost vector for the compact operational formulation
(3) from Section 3.3 of Legault, Cabral, and Sun (`arXiv:2508.05863v3`).

## Main declarations

- `BFEPInstance.linkingMat`, `BFEPInstance.linkingRHS`, `BFEPInstance.routeMat`,
  `BFEPInstance.routeRHS`, `BFEPInstance.compactNegMat`, `BFEPInstance.compactNegRHS`,
  `BFEPInstance.compactCostVec`.

## Source correspondence

- `main_revision_arxiv.tex:338-350`: compact matrix-vector
  operational formulation with linking charger constraints `(3b)` and route-separable
  constraints `(3c)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863

namespace BFEPInstance

section CompactForm

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Linking constraint matrix `A_r` of eq (3b) on route `r` (all entries nonnegative). -/
def linkingMat (r : R) :
    Matrix (OpLinkRow I J K inst.numIntervals)
      (OpVarIdx B I J K inst.batteryCap inst.numIntervals) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .depotCap i k t, .z b i' k' s t' =>
      if i' = i ∧ k' = k then
        ((Finset.range (inst.chargeTime r b i k s)).filter
          (fun l : ℕ ↦ t - ((l : ℕ) : ZMod inst.numIntervals) = t')).card
      else 0
    | .termCap j t, .wTilde j' t' =>
      if j' = j ∧ t' = t ∧ j ∈ inst.terminalsOf r then 1 else 0
    | _, _ => 0

lemma linkingMat_def (r : R) (row col) :
    inst.linkingMat r row col = match row, col with
      | .depotCap i k t, .z b i' k' s t' =>
        if i' = i ∧ k' = k then
          ((Finset.range (inst.chargeTime r b i k s)).filter
            (fun l : ℕ ↦ t - ((l : ℕ) : ZMod inst.numIntervals) = t')).card
        else 0
      | .termCap j t, .wTilde j' t' =>
        if j' = j ∧ t' = t ∧ j ∈ inst.terminalsOf r then 1 else 0
      | _, _ => 0 := by rfl

lemma linkingMat_nonneg (r : R) (row col) : 0 ≤ inst.linkingMat r row col := by
  rw [linkingMat_def]
  cases row <;> cases col <;> dsimp only <;> first | exact le_rfl | (split_ifs <;> positivity)

/-- Linking RHS `B \chi_p` of eq (3b). -/
def linkingRHS (xp : StrategicState R B I J K) :
    OpLinkRow I J K inst.numIntervals → ℝ
  | .depotCap i k _ => (xp.depotCharger i k : ℝ)
  | .termCap j _ => inst.fastSharing * (xp.termCharger j : ℝ)

@[simp] lemma linkingRHS_depotCap (xp : StrategicState R B I J K) (i : I) (k : K)
    (t : ZMod inst.numIntervals) :
    inst.linkingRHS xp (.depotCap i k t) = xp.depotCharger i k := by rfl

@[simp] lemma linkingRHS_termCap (xp : StrategicState R B I J K) (j : J)
    (t : ZMod inst.numIntervals) :
    inst.linkingRHS xp (.termCap j t) = inst.fastSharing * xp.termCharger j := by rfl

/-- Signed route-separable matrix `D_r` for `(3c)` so `D_r y_{pr} ≤ e_{pr} + E \eta_{pr}`. -/
def routeMat (r : R) :
    Matrix (OpRouteRow B J inst.batteryCap inst.numIntervals)
      (OpVarIdx B I J K inst.batteryCap inst.numIntervals) ℝ :=
  Matrix.of fun row col ↦ match row with
    | .demand t => match col with
      | .w _ _ t' => if t' = t then -1 else 0
      | .wTilde j t' => if t' = t ∧ j ∈ inst.terminalsOf r then -1 else 0
      | .wHat t' => if t' = t then -1 else 0
      | _ => 0
    | .flowFullPos b t =>
      let sb := inst.batteryCap b
      match col with
      | .w b' s' t' => if b' = b ∧ s'.1 = sb - 1 ∧ t' = t then 1 else 0
      | .v b' s' t' =>
        if b' = b ∧ s'.1 = sb then
          (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
        else 0
      | .z b' i k s' t' =>
        if hb : b' = b then
          if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
              ZMod inst.numIntervals)
          then -1 else 0
        else 0
      | _ => 0
    | .flowFullNeg b t =>
      let sb := inst.batteryCap b
      match col with
      | .w b' s' t' => if b' = b ∧ s'.1 = sb - 1 ∧ t' = t then -1 else 0
      | .v b' s' t' =>
        if b' = b ∧ s'.1 = sb then
          (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
        else 0
      | .z b' i k s' t' =>
        if hb : b' = b then
          if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
              ZMod inst.numIntervals)
          then 1 else 0
        else 0
      | _ => 0
    | .flowMidPos b s t =>
      if 1 ≤ s.1 then match col with
        | .w b' s' t' =>
          if b' = b then
            (if s'.1 = s.1 - 1 ∧ t' = t then (1 : ℝ) else 0) -
              (if s'.1 = s.1 ∧ t' = t - 1 then 1 else 0)
          else 0
        | .v b' s' t' =>
          if b' = b ∧ s'.1 = s.1 then
            (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
          else 0
        | .z b' _ _ s' t' => if b' = b ∧ s'.1 = s.1 ∧ t' = t then 1 else 0
        | _ => 0
      else 0
    | .flowMidNeg b s t =>
      if 1 ≤ s.1 then match col with
        | .w b' s' t' =>
          if b' = b then
            (if s'.1 = s.1 ∧ t' = t - 1 then (1 : ℝ) else 0) -
              (if s'.1 = s.1 - 1 ∧ t' = t then 1 else 0)
          else 0
        | .v b' s' t' =>
          if b' = b ∧ s'.1 = s.1 then
            (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
          else 0
        | .z b' _ _ s' t' => if b' = b ∧ s'.1 = s.1 ∧ t' = t then -1 else 0
        | _ => 0
      else 0
    | .flowEmptyPos b t => match col with
      | .z b' _ _ s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t then 1 else 0
      | .v b' s' t' =>
        if b' = b ∧ s'.1 = 0 then
          (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
        else 0
      | .w b' s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then -1 else 0
      | _ => 0
    | .flowEmptyNeg b t => match col with
      | .z b' _ _ s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t then -1 else 0
      | .v b' s' t' =>
        if b' = b ∧ s'.1 = 0 then
          (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
        else 0
      | .w b' s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then 1 else 0
      | _ => 0
    | .depotFleet b => match col with
      | .w b' _ t' => if b' = b ∧ t' = 0 then 1 else 0
      | .v b' _ t' => if b' = b ∧ t' = 0 then 1 else 0
      | .z b' i k s t' =>
        if hb : b' = b then
          ((Finset.range (inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s))).filter
            (fun l : ℕ ↦ -((l : ℕ) : ZMod inst.numIntervals) = t')).card
        else 0
      | _ => 0
    | .onRouteFleet t => match col with
      | .wTilde j t' => if t' = t ∧ j ∈ inst.terminalsOf r then 1 else 0
      | _ => 0
    | .convFleet t => match col with
      | .wHat t' => if t' = t then 1 else 0
      | _ => 0
    | .unusedTermPos j t => match col with
      | .wTilde j' t' => if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then 1 else 0
      | _ => 0
    | .unusedTermNeg j t => match col with
      | .wTilde j' t' => if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then -1 else 0
      | _ => 0

lemma routeMat_def (r : R) (row col) :
    inst.routeMat r row col = match row with
      | .demand t => match col with
        | .w _ _ t' => if t' = t then -1 else 0
        | .wTilde j t' => if t' = t ∧ j ∈ inst.terminalsOf r then -1 else 0
        | .wHat t' => if t' = t then -1 else 0
        | _ => 0
      | .flowFullPos b t =>
        let sb := inst.batteryCap b
        match col with
        | .w b' s' t' => if b' = b ∧ s'.1 = sb - 1 ∧ t' = t then 1 else 0
        | .v b' s' t' =>
          if b' = b ∧ s'.1 = sb then
            (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
          else 0
        | .z b' i k s' t' =>
          if hb : b' = b then
            if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
                ZMod inst.numIntervals)
            then -1 else 0
          else 0
        | _ => 0
      | .flowFullNeg b t =>
        let sb := inst.batteryCap b
        match col with
        | .w b' s' t' => if b' = b ∧ s'.1 = sb - 1 ∧ t' = t then -1 else 0
        | .v b' s' t' =>
          if b' = b ∧ s'.1 = sb then
            (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
          else 0
        | .z b' i k s' t' =>
          if hb : b' = b then
            if t' = t - ((inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s') : ℕ) :
                ZMod inst.numIntervals)
            then 1 else 0
          else 0
        | _ => 0
      | .flowMidPos b s t =>
        if 1 ≤ s.1 then match col with
          | .w b' s' t' =>
            if b' = b then
              (if s'.1 = s.1 - 1 ∧ t' = t then (1 : ℝ) else 0) -
                (if s'.1 = s.1 ∧ t' = t - 1 then 1 else 0)
            else 0
          | .v b' s' t' =>
            if b' = b ∧ s'.1 = s.1 then
              (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
            else 0
          | .z b' _ _ s' t' => if b' = b ∧ s'.1 = s.1 ∧ t' = t then 1 else 0
          | _ => 0
        else 0
      | .flowMidNeg b s t =>
        if 1 ≤ s.1 then match col with
          | .w b' s' t' =>
            if b' = b then
              (if s'.1 = s.1 ∧ t' = t - 1 then (1 : ℝ) else 0) -
                (if s'.1 = s.1 - 1 ∧ t' = t then 1 else 0)
            else 0
          | .v b' s' t' =>
            if b' = b ∧ s'.1 = s.1 then
              (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
            else 0
          | .z b' _ _ s' t' => if b' = b ∧ s'.1 = s.1 ∧ t' = t then -1 else 0
          | _ => 0
        else 0
      | .flowEmptyPos b t => match col with
        | .z b' _ _ s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t then 1 else 0
        | .v b' s' t' =>
          if b' = b ∧ s'.1 = 0 then
            (if t' = t then (1 : ℝ) else 0) - (if t' = t - 1 then 1 else 0)
          else 0
        | .w b' s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then -1 else 0
        | _ => 0
      | .flowEmptyNeg b t => match col with
        | .z b' _ _ s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t then -1 else 0
        | .v b' s' t' =>
          if b' = b ∧ s'.1 = 0 then
            (if t' = t - 1 then (1 : ℝ) else 0) - (if t' = t then 1 else 0)
          else 0
        | .w b' s' t' => if b' = b ∧ s'.1 = 0 ∧ t' = t - 1 then 1 else 0
        | _ => 0
      | .depotFleet b => match col with
        | .w b' _ t' => if b' = b ∧ t' = 0 then 1 else 0
        | .v b' _ t' => if b' = b ∧ t' = 0 then 1 else 0
        | .z b' i k s t' =>
          if hb : b' = b then
            ((Finset.range (inst.chargeTime r b i k (Fin.cast (congrArg _ hb) s))).filter
              (fun l : ℕ ↦ -((l : ℕ) : ZMod inst.numIntervals) = t')).card
          else 0
        | _ => 0
      | .onRouteFleet t => match col with
        | .wTilde j t' => if t' = t ∧ j ∈ inst.terminalsOf r then 1 else 0
        | _ => 0
      | .convFleet t => match col with
        | .wHat t' => if t' = t then 1 else 0
        | _ => 0
      | .unusedTermPos j t => match col with
        | .wTilde j' t' => if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then 1 else 0
        | _ => 0
      | .unusedTermNeg j t => match col with
        | .wTilde j' t' => if j ∉ inst.terminalsOf r ∧ j' = j ∧ t' = t then -1 else 0
        | _ => 0 := by rfl

/-- Combined route RHS `e_{pr} + E \eta_{pr}` for eq (3c). -/
def routeRHS (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R) :
    OpRouteRow B J inst.batteryCap inst.numIntervals → ℝ
  | .demand t => -(inst.demand p r t : ℝ)
  | .depotFleet b => (xp.depotBeb r b : ℝ)
  | .onRouteFleet _ => (xp.onRouteBeb r : ℝ)
  | .convFleet _ => (xp.convBus r : ℝ)
  | _ => 0

lemma routeRHS_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (r : R)
    (row : OpRouteRow B J inst.batteryCap inst.numIntervals) :
    inst.routeRHS p xp r row = match row with
      | .demand t => -(inst.demand p r t : ℝ)
      | .depotFleet b => (xp.depotBeb r b : ℝ)
      | .onRouteFleet _ => (xp.onRouteBeb r : ℝ)
      | .convFleet _ => (xp.convBus r : ℝ)
      | _ => 0 := by rfl

/-- Full negated constraint matrix `-M` for `LinearProgramming.IsIneqPrimalFeasible (-M) (-rhs) y`
matching `M y ≤ rhs, y ≥ 0`. -/
def compactNegMat :
    Matrix (OpTotalRow R B I J K inst.batteryCap inst.numIntervals)
      (OpTotalCol R B I J K inst.batteryCap inst.numIntervals) ℝ :=
  Matrix.of fun row col ↦ match row with
    | .inl lrow => -(inst.linkingMat col.1 lrow col.2)
    | .inr (r, rrow) => if col.1 = r then -(inst.routeMat r rrow col.2) else 0

lemma compactNegMat_def (row col) :
    inst.compactNegMat row col = match row with
      | .inl lrow => -(inst.linkingMat col.1 lrow col.2)
      | .inr (r, rrow) => if col.1 = r then -(inst.routeMat r rrow col.2) else 0 := by rfl

/-- Negated combined RHS `-(B \chi_p, {e_{pr} + E \eta_{pr}}_r)`. -/
def compactNegRHS (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ
  | .inl lrow => -(inst.linkingRHS xp lrow)
  | .inr (r, rrow) => -(inst.routeRHS p xp r rrow)

lemma compactNegRHS_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) (row) :
    inst.compactNegRHS p xp row = match row with
      | .inl lrow => -(inst.linkingRHS xp lrow)
      | .inr (r, rrow) => -(inst.routeRHS p xp r rrow) := by rfl

/-- Combined objective cost vector `c^y_{p}` matching `operationalCost p y`. -/
def compactCostVec (p : Fin inst.numPeriods) :
    OpTotalCol R B I J K inst.batteryCap inst.numIntervals → ℝ
  | (r, .w b s t) => inst.serviceCost p r b s t
  | (r, .v b s t) => inst.idleCost p r b s t
  | (r, .z b i k s t) => inst.chargeCost p r b i k s t
  | (r, .wTilde j t) => if j ∈ inst.terminalsOf r then inst.onRouteCost p r j t else 0
  | (r, .wHat t) => inst.convCost p r t

lemma compactCostVec_def (p : Fin inst.numPeriods)
    (col : OpTotalCol R B I J K inst.batteryCap inst.numIntervals) :
    inst.compactCostVec p col = match col with
      | (r, .w b s t) => inst.serviceCost p r b s t
      | (r, .v b s t) => inst.idleCost p r b s t
      | (r, .z b i k s t) => inst.chargeCost p r b i k s t
      | (r, .wTilde j t) => if j ∈ inst.terminalsOf r then inst.onRouteCost p r j t else 0
      | (r, .wHat t) => inst.convCost p r t := by rfl

lemma compactCostVec_nonneg (p : Fin inst.numPeriods) (col) :
    0 ≤ inst.compactCostVec p col := by
  rw [compactCostVec_def]
  rcases col with ⟨r, col⟩
  cases col with
  | w b s t => exact inst.serviceCost_nonneg p r b s t
  | v b s t => exact inst.idleCost_nonneg p r b s t
  | z b i k s t => exact inst.chargeCost_nonneg p r b i k s t
  | wTilde j t =>
    dsimp only; split_ifs <;> [exact inst.onRouteCost_nonneg p r j t; exact le_rfl]
  | wHat t => exact inst.convCost_nonneg p r t

end CompactForm

end BFEPInstance

end Papers.arxiv_2508_05863
