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

public import Papers.arxiv_2508_05863.FleetSizeBounds
public import Papers.arxiv_2508_05863.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Arc Selection Restriction Heuristic (Algorithm 2)

Formalizes Section 4.3 (Algorithm 2, `main_revision_arxiv.tex:646-678`) of Legault, Cabral,
and Sun (`arXiv:2508.05863v3`) under standard Lean axioms:

- **Depot schedule arc masks**: `DepotArcMask`, lattice order and join (`PartialOrder`,
  `SemilatticeSup`, `Top`), `OperationalVars.RespectsMask`, and active-arc extraction `arcsOfVars`.
- **Phase-1 relaxed arc generation (`alg:arc_selection`, `main_revision_arxiv.tex:662-672`)**:
  no-early-charging LP relaxation `IsLP2OperationalFeasible`, single-type depot fleet lower bound
  `IsSingleTypeMinFleetFeasible` / `singleTypeMinFleetLB`, single-route arc generation problem
  `IsSingleRouteArcGenFeasible`, and union mask `singleRouteMask`.
- **Phases 2–4 restricted formulations and exact bounds (`alg:arc_selection`,
  `main_revision_arxiv.tex:673-675`)**: `IsRestrictedOperationalFeasible`,
  `restrictedOperationalValue`, `restrictedTotalCost`, `restrictedOptimalValue`, antitonicity
  (`restrictedOptimalValue_antitone`), top equivalence
  `bfepOptimalValue_eq_restrictedOptimalValue_top`, nesting hierarchy `arcSelection_nesting_bounds`,
  warm-start preservation (`arcSelection_warmStart_preserved`), and a strict improvement witness.

## Source correspondence

- `main_revision_arxiv.tex:646-656`: four-phase arc selection
  method.
- `main_revision_arxiv.tex:658-678`: Algorithm 2 pseudocode, nesting
  hierarchy `E^{LP1} ∪ E^{LP2} ⊆ E^{LP1} ∪ E^{LP2} ∪ E^{SR} ⊆ E^{all}`, and warm-start
  propagation.
-/

public section

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

/-! ### Private EReal Helpers -/

section Helpers

private lemma ereal_coe_finset_sum_as {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : EReal) = ∑ a ∈ s, (f a : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_le_sum {α : Type*} (s : Finset α) {f g : α → EReal}
    (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a :=
  Finset.sum_le_sum h

end Helpers

/-! ### Depot Flow Arc Masks (`alg:arc_selection`) -/

section ArcMasks

/-- Allowed subset mask over depot BEB flow arcs `(w, v, z)` (`alg:arc_selection`). -/
@[ext]
structure DepotArcMask (R B I K : Type*) (cap : B → ℕ) (T : ℕ) where
  /-- Allowed depot BEB service arcs `w^p_{rbs}(t)`. -/
  wAllowed : R → (b : B) → Set (Fin (cap b) × ZMod T)
  /-- Allowed depot BEB idling arcs `v^p_{rbs}(t)`. -/
  vAllowed : R → (b : B) → Set (Fin (cap b + 1) × ZMod T)
  /-- Allowed depot BEB charging arcs `z^p_{rbiks}(t)`. -/
  zAllowed : R → (b : B) → I → K → Set (Fin (cap b) × ZMod T)

section DepotArcMaskInstances

variable {R B I K : Type*} {cap : B → ℕ} {T : ℕ}

/-- Componentwise subset inclusion order on depot flow arc masks. -/
scoped instance instLEDepotArcMask : LE (DepotArcMask R B I K cap T) where
  le m₁ m₂ :=
    (∀ r b, m₁.wAllowed r b ⊆ m₂.wAllowed r b) ∧
    (∀ r b, m₁.vAllowed r b ⊆ m₂.vAllowed r b) ∧
    (∀ r b i k, m₁.zAllowed r b i k ⊆ m₂.zAllowed r b i k)

/-- Partial order on depot flow arc masks induced by componentwise subset inclusion. -/
scoped instance instPartialOrderDepotArcMask : PartialOrder (DepotArcMask R B I K cap T) where
  le_refl _ := ⟨fun _ _ ↦ Set.Subset.rfl, fun _ _ ↦ Set.Subset.rfl,
    fun _ _ _ _ ↦ Set.Subset.rfl⟩
  le_trans _ _ _ h12 h23 :=
    ⟨fun r b ↦ (h12.1 r b).trans (h23.1 r b),
     fun r b ↦ (h12.2.1 r b).trans (h23.2.1 r b),
     fun r b i k ↦ (h12.2.2 r b i k).trans (h23.2.2 r b i k)⟩
  le_antisymm m₁ m₂ h12 h21 := by
    ext r b x
    · exact ⟨fun h ↦ h12.1 r b h, fun h ↦ h21.1 r b h⟩
    · exact ⟨fun h ↦ h12.2.1 r b h, fun h ↦ h21.2.1 r b h⟩
    · exact ⟨fun h ↦ h12.2.2 r b _ _ h, fun h ↦ h21.2.2 r b _ _ h⟩

/-- Join-semilattice structure on depot flow arc masks given by componentwise union. -/
scoped instance instSemilatticeSupDepotArcMask :
    SemilatticeSup (DepotArcMask R B I K cap T) where
  sup m₁ m₂ :=
    { wAllowed := fun r b ↦ m₁.wAllowed r b ∪ m₂.wAllowed r b
      vAllowed := fun r b ↦ m₁.vAllowed r b ∪ m₂.vAllowed r b
      zAllowed := fun r b i k ↦ m₁.zAllowed r b i k ∪ m₂.zAllowed r b i k }
  le_sup_left _ _ := ⟨fun _ _ ↦ Set.subset_union_left, fun _ _ ↦ Set.subset_union_left,
    fun _ _ _ _ ↦ Set.subset_union_left⟩
  le_sup_right _ _ := ⟨fun _ _ ↦ Set.subset_union_right, fun _ _ ↦ Set.subset_union_right,
    fun _ _ _ _ ↦ Set.subset_union_right⟩
  sup_le _ _ _ h1 h2 :=
    ⟨fun r b ↦ Set.union_subset (h1.1 r b) (h2.1 r b),
     fun r b ↦ Set.union_subset (h1.2.1 r b) (h2.2.1 r b),
     fun r b i k ↦ Set.union_subset (h1.2.2 r b i k) (h2.2.2 r b i k)⟩

/-- Top depot flow arc mask permitting all depot service, idling, and charging arcs. -/
scoped instance instTopDepotArcMask : Top (DepotArcMask R B I K cap T) where
  top :=
    { wAllowed := fun _ _ ↦ Set.univ
      vAllowed := fun _ _ ↦ Set.univ
      zAllowed := fun _ _ _ _ ↦ Set.univ }

end DepotArcMaskInstances

namespace DepotArcMask

variable {R B I K : Type*} {cap : B → ℕ} {T : ℕ}

lemma le_def (m₁ m₂ : DepotArcMask R B I K cap T) :
    m₁ ≤ m₂ ↔
      (∀ r b, m₁.wAllowed r b ⊆ m₂.wAllowed r b) ∧
      (∀ r b, m₁.vAllowed r b ⊆ m₂.vAllowed r b) ∧
      (∀ r b i k, m₁.zAllowed r b i k ⊆ m₂.zAllowed r b i k) := Iff.rfl

lemma le_top (m : DepotArcMask R B I K cap T) : m ≤ ⊤ :=
  ⟨fun _ _ ↦ Set.subset_univ _, fun _ _ ↦ Set.subset_univ _,
   fun _ _ _ _ ↦ Set.subset_univ _⟩

end DepotArcMask

/-- Operational variables `y` respect `mask` if all disallowed depot flow arcs vanish. -/
def OperationalVars.RespectsMask {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α : Type*}
    [Zero α] (y : OperationalVars R B I J K cap T α)
    (mask : DepotArcMask R B I K cap T) : Prop :=
  (∀ r b s t, (s, t) ∉ mask.wAllowed r b → y.w r b s t = 0) ∧
  (∀ r b s t, (s, t) ∉ mask.vAllowed r b → y.v r b s t = 0) ∧
  (∀ r b i k s t, (s, t) ∉ mask.zAllowed r b i k → y.z r b i k s t = 0)

lemma OperationalVars.respectsMask_def {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α : Type*}
    [Zero α] (y : OperationalVars R B I J K cap T α)
    (mask : DepotArcMask R B I K cap T) :
    y.RespectsMask mask =
      ((∀ r b s t, (s, t) ∉ mask.wAllowed r b → y.w r b s t = 0) ∧
       (∀ r b s t, (s, t) ∉ mask.vAllowed r b → y.v r b s t = 0) ∧
       (∀ r b i k s t, (s, t) ∉ mask.zAllowed r b i k → y.z r b i k s t = 0)) := by rfl

lemma OperationalVars.respectsMask_iff {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α : Type*}
    [Zero α] (y : OperationalVars R B I J K cap T α)
    (mask : DepotArcMask R B I K cap T) :
    y.RespectsMask mask ↔
      (∀ r b s t, (s, t) ∉ mask.wAllowed r b → y.w r b s t = 0) ∧
      (∀ r b s t, (s, t) ∉ mask.vAllowed r b → y.v r b s t = 0) ∧
      (∀ r b i k s t, (s, t) ∉ mask.zAllowed r b i k → y.z r b i k s t = 0) := by rfl

lemma OperationalVars.respectsMask_top {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α : Type*}
    [Zero α] (y : OperationalVars R B I J K cap T α) :
    y.RespectsMask (⊤ : DepotArcMask R B I K cap T) :=
  ⟨fun _ _ _ _ h ↦ absurd (Set.mem_univ _) h, fun _ _ _ _ h ↦ absurd (Set.mem_univ _) h,
   fun _ _ _ _ _ _ h ↦ absurd (Set.mem_univ _) h⟩

lemma OperationalVars.respectsMask_mono {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α : Type*}
    [Zero α] {y : OperationalVars R B I J K cap T α}
    {m₁ m₂ : DepotArcMask R B I K cap T} (hle : m₁ ≤ m₂) (hy : y.RespectsMask m₁) :
    y.RespectsMask m₂ :=
  ⟨fun r b s t hnot ↦ hy.1 r b s t fun hm ↦ hnot (hle.1 r b hm),
   fun r b s t hnot ↦ hy.2.1 r b s t fun hm ↦ hnot (hle.2.1 r b hm),
   fun r b i k s t hnot ↦ hy.2.2 r b i k s t fun hm ↦ hnot (hle.2.2 r b i k hm)⟩

/-- Active flow arc mask `(w > 0, v > 0, z > 0)` extracted from an operational schedule `y`
(`alg:arc_selection`, `main_revision_arxiv.tex:662-668`). -/
def arcsOfVars {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℝ) : DepotArcMask R B I K cap T where
  wAllowed r b := {st | 0 < y.w r b st.1 st.2}
  vAllowed r b := {st | 0 < y.v r b st.1 st.2}
  zAllowed r b i k := {st | 0 < y.z r b i k st.1 st.2}

lemma arcsOfVars_wAllowed {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℝ) (r : R) (b : B) (s : Fin (cap b)) (t : ZMod T) :
    (s, t) ∈ (arcsOfVars y).wAllowed r b ↔ 0 < y.w r b s t := by rfl

lemma arcsOfVars_vAllowed {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℝ) (r : R) (b : B) (s : Fin (cap b + 1)) (t : ZMod T) :
    (s, t) ∈ (arcsOfVars y).vAllowed r b ↔ 0 < y.v r b s t := by rfl

lemma arcsOfVars_zAllowed {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℝ) (r : R) (b : B) (i : I) (k : K)
    (s : Fin (cap b)) (t : ZMod T) :
    (s, t) ∈ (arcsOfVars y).zAllowed r b i k ↔ 0 < y.z r b i k s t := by rfl

lemma respectsMask_arcsOfVars {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    {y : OperationalVars R B I J K cap T ℝ}
    (hw : ∀ r b s t, 0 ≤ y.w r b s t)
    (hv : ∀ r b s t, 0 ≤ y.v r b s t)
    (hz : ∀ r b i k s t, 0 ≤ y.z r b i k s t) :
    y.RespectsMask (arcsOfVars y) :=
  ⟨fun r b s t h ↦ le_antisymm (not_lt.mp h) (hw r b s t),
   fun r b s t h ↦ le_antisymm (not_lt.mp h) (hv r b s t),
   fun r b i k s t h ↦ le_antisymm (not_lt.mp h) (hz r b i k s t)⟩

end ArcMasks

/-! ### Phase 1 Arc Generation and Phases 2–4 Restricted Optimization -/

namespace BFEPInstance

section ArcSelectionOpt

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Phase-1 `LP2` operational feasibility without early charging (`S^z_b = {0}`,
`alg:arc_selection`, `main_revision_arxiv.tex:663`). -/
def IsLP2OperationalFeasible (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : Prop :=
  inst.IsOperationalLPFeasible p xp y ∧
  ∀ r b i k (s : Fin (inst.batteryCap b)) t, s.1 ≠ 0 → y.z r b i k s t = 0

lemma isLP2OperationalFeasible_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.IsLP2OperationalFeasible p xp y =
      (inst.IsOperationalLPFeasible p xp y ∧
        ∀ r b i k (s : Fin (inst.batteryCap b)) t, s.1 ≠ 0 → y.z r b i k s t = 0) := by rfl

lemma isLP2OperationalFeasible_iff {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} :
    inst.IsLP2OperationalFeasible p xp y ↔
      inst.IsOperationalLPFeasible p xp y ∧
      ∀ r b i k (s : Fin (inst.batteryCap b)) t, s.1 ≠ 0 → y.z r b i k s t = 0 := Iff.rfl

lemma IsLP2OperationalFeasible.toLP {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsLP2OperationalFeasible p xp y) :
    inst.IsOperationalLPFeasible p xp y := hy.1

/-- Restricted single-route, single-depot-BEB-type `b` fleet feasibility for Phase 1
(`alg:arc_selection`, `main_revision_arxiv.tex:666`), fixing all other depot BEB types `b' ≠ b` to
`0`. -/
def IsSingleTypeMinFleetFeasible (p : Fin inst.numPeriods) (r : R) (b : B) (m ηBarB : ℕ)
    (ηTilde ηHat : ℕ) (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  inst.IsMinFleetFeasible p r m (fun b' ↦ if b' = b then ηBarB else 0) ηTilde ηHat y

lemma isSingleTypeMinFleetFeasible_def (p : Fin inst.numPeriods) (r : R) (b : B)
    (m ηBarB ηTilde ηHat : ℕ)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsSingleTypeMinFleetFeasible p r b m ηBarB ηTilde ηHat y =
      inst.IsMinFleetFeasible p r m (fun b' ↦ if b' = b then ηBarB else 0) ηTilde ηHat y := by rfl

/-- Single-type minimum depot BEB fleet size `\bar{\eta}^{LB}_{prb}(m)` (`alg:arc_selection`,
`main_revision_arxiv.tex:666`). -/
noncomputable def singleTypeMinFleetLB (p : Fin inst.numPeriods) (r : R) (b : B) (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ ηTilde ηHat y, inst.IsSingleTypeMinFleetFeasible p r b m k ηTilde ηHat y}

lemma singleTypeMinFleetLB_def (p : Fin inst.numPeriods) (r : R) (b : B) (m : ℕ) :
    inst.singleTypeMinFleetLB p r b m =
      sInf {k : ℕ | ∃ ηTilde ηHat y, inst.IsSingleTypeMinFleetFeasible p r b m k ηTilde ηHat y} :=
  by rfl

lemma minDepotFleetLB_le_singleTypeMinFleetLB {p : Fin inst.numPeriods} {r : R} {b : B} {m : ℕ}
    (hfeas : ∃ k ηTilde ηHat y, inst.IsSingleTypeMinFleetFeasible p r b m k ηTilde ηHat y) :
    inst.minDepotFleetLB p r m ≤ inst.singleTypeMinFleetLB p r b m := by
  classical
  have hmem : inst.singleTypeMinFleetLB p r b m ∈
      {k : ℕ | ∃ ηTilde ηHat y, inst.IsSingleTypeMinFleetFeasible p r b m k ηTilde ηHat y} :=
    Nat.sInf_mem hfeas
  obtain ⟨ηTilde, ηHat, y, hy⟩ := hmem
  have hsum : (∑ b' : B, if b' = b then inst.singleTypeMinFleetLB p r b m else 0) =
      inst.singleTypeMinFleetLB p r b m := by
    rw [Finset.sum_ite_eq' Finset.univ b (fun _ ↦ inst.singleTypeMinFleetLB p r b m)]
    exact ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ b))
  exact (inst.minDepotFleetLB_le_of_feasible hy).trans_eq hsum

/-- Feasibility in the single-route depot BEB scheduling problem of `alg:arc_selection`
(`main_revision_arxiv.tex:667`) with `\bar{\eta}^p_{rb} = \bar{\eta}^{LB}_{prb}(m)` and
`\bar{\eta}^p_{rb'} = 0` for `b' ≠ b`. -/
def IsSingleRouteArcGenFeasible (p : Fin inst.numPeriods) (r : R) (b : B) (m : ℕ)
    (ηTilde ηHat : ℕ) (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  inst.IsSingleTypeMinFleetFeasible p r b m (inst.singleTypeMinFleetLB p r b m) ηTilde ηHat y

lemma isSingleRouteArcGenFeasible_def (p : Fin inst.numPeriods) (r : R) (b : B) (m : ℕ)
    (ηTilde ηHat : ℕ) (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsSingleRouteArcGenFeasible p r b m ηTilde ηHat y =
      inst.IsSingleTypeMinFleetFeasible p r b m (inst.singleTypeMinFleetLB p r b m) ηTilde ηHat y :=
  by rfl

/-- Union mask `\mathcal{E}^{SR}_p` collected across single-route subproblems `(r, b, m)` for
`m < inst.peakRouteDemand p r` (`alg:arc_selection`, `main_revision_arxiv.tex:668-672`). -/
def singleRouteMask (p : Fin inst.numPeriods)
    (ySR : R → B → ℕ → OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    DepotArcMask R B I K inst.batteryCap inst.numIntervals where
  wAllowed r b := {st | ∃ m < inst.peakRouteDemand p r, 0 < (ySR r b m).w r b st.1 st.2}
  vAllowed r b := {st | ∃ m < inst.peakRouteDemand p r, 0 < (ySR r b m).v r b st.1 st.2}
  zAllowed r b i k := {st | ∃ m < inst.peakRouteDemand p r, 0 < (ySR r b m).z r b i k st.1 st.2}

lemma arcsOfVars_singleRoute_le_singleRouteMask {p : Fin inst.numPeriods}
    {ySR : R → B → ℕ → OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    {r : R} {b : B} {m : ℕ} (hm : m < inst.peakRouteDemand p r) :
    (∀ s t, 0 < (ySR r b m).w r b s t → (s, t) ∈ (inst.singleRouteMask p ySR).wAllowed r b) ∧
    (∀ s t, 0 < (ySR r b m).v r b s t → (s, t) ∈ (inst.singleRouteMask p ySR).vAllowed r b) ∧
    (∀ i k s t, 0 < (ySR r b m).z r b i k s t →
      (s, t) ∈ (inst.singleRouteMask p ySR).zAllowed r b i k) :=
  ⟨fun _ _ h ↦ ⟨m, hm, h⟩, fun _ _ h ↦ ⟨m, hm, h⟩, fun _ _ _ _ h ↦ ⟨m, hm, h⟩⟩

/-- Period-`p` restricted integer operational feasibility under arc mask `mask`
(`alg:arc_selection`, `main_revision_arxiv.tex:673-674`). -/
def IsRestrictedOperationalFeasible (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  inst.IsOperationalFeasible p xp y ∧ y.RespectsMask mask

lemma isRestrictedOperationalFeasible_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsRestrictedOperationalFeasible p xp mask y =
      (inst.IsOperationalFeasible p xp y ∧ y.RespectsMask mask) := by rfl

lemma isRestrictedOperationalFeasible_iff {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ} :
    inst.IsRestrictedOperationalFeasible p xp mask y ↔
      inst.IsOperationalFeasible p xp y ∧ y.RespectsMask mask := Iff.rfl

lemma isRestrictedOperationalFeasible_mono_mask {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {m₁ m₂ : DepotArcMask R B I K inst.batteryCap inst.numIntervals}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hle : m₁ ≤ m₂) (hy : inst.IsRestrictedOperationalFeasible p xp m₁ y) :
    inst.IsRestrictedOperationalFeasible p xp m₂ y :=
  ⟨hy.1, OperationalVars.respectsMask_mono hle hy.2⟩

lemma isRestrictedOperationalFeasible_top_iff {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ} :
    inst.IsRestrictedOperationalFeasible p xp ⊤ y ↔ inst.IsOperationalFeasible p xp y :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, y.respectsMask_top⟩⟩

/-- Period-`p` restricted operational value `\mathcal{Q}_p(x_p \mid E) ∈ EReal`. -/
noncomputable def restrictedOperationalValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K)
    (mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals) : EReal :=
  sInf ((fun y ↦ (inst.operationalCost p y.toReal : EReal)) ''
    {y | inst.IsRestrictedOperationalFeasible p xp mask y})

lemma restrictedOperationalValue_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals) :
    inst.restrictedOperationalValue p xp mask =
      sInf ((fun y ↦ (inst.operationalCost p y.toReal : EReal)) ''
        {y | inst.IsRestrictedOperationalFeasible p xp mask y}) := by rfl

lemma restrictedOperationalValue_nonneg (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals) :
    0 ≤ inst.restrictedOperationalValue p xp mask := by
  rw [restrictedOperationalValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, _, rfl⟩
  exact EReal.coe_nonneg.mpr
    (inst.operationalCost_nonneg p (operationalVars_nonneg_toReal inst y))

lemma restrictedOperationalValue_le_cost {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {mask : DepotArcMask R B I K inst.batteryCap inst.numIntervals}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsRestrictedOperationalFeasible p xp mask y) :
    inst.restrictedOperationalValue p xp mask ≤ (inst.operationalCost p y.toReal : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

lemma restrictedOperationalValue_antitone (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) :
    Antitone (inst.restrictedOperationalValue p xp) := fun _ _ hle ↦ by
  rw [restrictedOperationalValue_def, restrictedOperationalValue_def]
  exact sInf_le_sInf fun _ ⟨y, hy, h⟩ ↦
    ⟨y, inst.isRestrictedOperationalFeasible_mono_mask hle hy, h⟩

lemma restrictedOperationalValue_top (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.restrictedOperationalValue p xp ⊤ = inst.operationalValue p xp := by
  rw [restrictedOperationalValue_def, operationalValue_def]
  congr 1; ext z
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy.1, h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, inst.isRestrictedOperationalFeasible_top_iff.mpr hy, h⟩⟩

/-- Restricted BFEP total objective given per-period arc masks `masks`. -/
noncomputable def restrictedTotalCost
    (masks : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals)
    (x : StrategicPlan R B I J K inst.numPeriods) : EReal :=
  ∑ p : Fin inst.numPeriods, ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
    ((inst.periodInvestCost x p : EReal) +
      ((inst.maintCost p (x p).toRealVec : EReal) +
        inst.restrictedOperationalValue p (x p) (masks p)))

lemma restrictedTotalCost_def
    (masks : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals)
    (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.restrictedTotalCost masks x =
      ∑ p : Fin inst.numPeriods, ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
        ((inst.periodInvestCost x p : EReal) +
          ((inst.maintCost p (x p).toRealVec : EReal) +
            inst.restrictedOperationalValue p (x p) (masks p))) := by rfl

lemma restrictedTotalCost_mono_mask
    {m₁ m₂ : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals}
    (hle : m₁ ≤ m₂) (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.restrictedTotalCost m₂ x ≤ inst.restrictedTotalCost m₁ x := by
  rw [restrictedTotalCost_def, restrictedTotalCost_def]
  refine ereal_sum_le_sum Finset.univ fun p _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_
    (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le _))
  exact add_le_add_right
    (add_le_add_right (inst.restrictedOperationalValue_antitone p (x p) (hle p)) _) _

lemma restrictedTotalCost_top (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.restrictedTotalCost (fun _ ↦ ⊤) x = inst.bfepTotalCost x := by
  rw [restrictedTotalCost_def, bfepTotalCost_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [periodOperCost_def, inst.restrictedOperationalValue_top p (x p)]

/-- Optimal value of the arc-restricted BFEP formulation under per-period masks `masks`. -/
noncomputable def restrictedOptimalValue
    (masks : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals) :
    EReal :=
  sInf (inst.restrictedTotalCost masks '' {x | inst.IsStrategicFeasible x})

lemma restrictedOptimalValue_def
    (masks : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals) :
    inst.restrictedOptimalValue masks =
      sInf (inst.restrictedTotalCost masks '' {x | inst.IsStrategicFeasible x}) := by rfl

/-- Increasing allowed arc sets cannot raise the restricted BFEP optimal value (`alg:arc_selection`
phases 2–4). -/
theorem restrictedOptimalValue_antitone :
    Antitone inst.restrictedOptimalValue := fun m₁ m₂ hle ↦ by
  rw [restrictedOptimalValue_def, restrictedOptimalValue_def]
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  calc sInf (inst.restrictedTotalCost m₂ '' {x | inst.IsStrategicFeasible x})
      ≤ inst.restrictedTotalCost m₂ x := sInf_le ⟨x, hx, rfl⟩
    _ ≤ inst.restrictedTotalCost m₁ x := inst.restrictedTotalCost_mono_mask hle x

/-- Removing all arc restrictions (`mask = ⊤`) recovers the exact BFEP optimal value
(`alg:arc_selection` phase 4). -/
theorem bfepOptimalValue_eq_restrictedOptimalValue_top :
    inst.bfepOptimalValue = inst.restrictedOptimalValue (fun _ ↦ ⊤) := by
  rw [bfepOptimalValue_def, restrictedOptimalValue_def]
  congr 1; ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, inst.restrictedTotalCost_top x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (inst.restrictedTotalCost_top x).symm⟩

/-- Every arc-restricted BFEP formulation provides a valid primal upper bound on the global
optimal value (`alg:arc_selection`, `main_revision_arxiv.tex:673-675`). -/
theorem bfepOptimalValue_le_restrictedOptimalValue
    (masks : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals) :
    inst.bfepOptimalValue ≤ inst.restrictedOptimalValue masks := by
  rw [inst.bfepOptimalValue_eq_restrictedOptimalValue_top]
  exact inst.restrictedOptimalValue_antitone fun p ↦ (masks p).le_top

/-- Exact nesting upper-bound chain across Phases 2, 3, and 4 of Algorithm 2
(`alg:arc_selection`, `main_revision_arxiv.tex:673-675`):
`z* = z(E^{all}) ≤ z(E^{LP1} ∪ E^{LP2} ∪ E^{SR}) ≤ z(E^{LP1} ∪ E^{LP2})`. -/
theorem arcSelection_nesting_bounds
    (mLP1 mLP2 mSR : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals) :
    inst.bfepOptimalValue = inst.restrictedOptimalValue (fun _ ↦ ⊤) ∧
    inst.restrictedOptimalValue (fun _ ↦ ⊤) ≤
      inst.restrictedOptimalValue (fun p ↦ mLP1 p ⊔ mLP2 p ⊔ mSR p) ∧
    inst.restrictedOptimalValue (fun p ↦ mLP1 p ⊔ mLP2 p ⊔ mSR p) ≤
      inst.restrictedOptimalValue (fun p ↦ mLP1 p ⊔ mLP2 p) :=
  ⟨inst.bfepOptimalValue_eq_restrictedOptimalValue_top,
   inst.restrictedOptimalValue_antitone fun p ↦ (mLP1 p ⊔ mLP2 p ⊔ mSR p).le_top,
   inst.restrictedOptimalValue_antitone fun _ ↦ le_sup_left⟩

/-- Warm-start preservation across Phases 2–4 (`alg:arc_selection`,
`main_revision_arxiv.tex:673-675`): any incumbent `(x, y)` feasible under `masks₁` remains
feasible under any superset `masks₂ ≥ masks₁` and yields a valid upper bound on
`restrictedOptimalValue masks₂` and `bfepOptimalValue`. -/
theorem arcSelection_warmStart_preserved
    {m₁ m₂ : Fin inst.numPeriods → DepotArcMask R B I K inst.batteryCap inst.numIntervals}
    (hle : m₁ ≤ m₂)
    {x : StrategicPlan R B I J K inst.numPeriods}
    {y : Fin inst.numPeriods →
      OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hx : inst.IsStrategicFeasible x)
    (hy : ∀ p : Fin inst.numPeriods, inst.IsRestrictedOperationalFeasible p (x p) (m₁ p) (y p)) :
    (∀ p : Fin inst.numPeriods, inst.IsRestrictedOperationalFeasible p (x p) (m₂ p) (y p)) ∧
    inst.restrictedOptimalValue m₂ ≤ inst.restrictedTotalCost m₂ x ∧
    inst.restrictedTotalCost m₂ x ≤ inst.restrictedTotalCost m₁ x ∧
    inst.bfepOptimalValue ≤
      ((∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1) *
        (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec +
          inst.operationalCost p (y p).toReal) : ℝ) : EReal) := by
  have hy2 : ∀ p, inst.IsRestrictedOperationalFeasible p (x p) (m₂ p) (y p) :=
    fun p ↦ inst.isRestrictedOperationalFeasible_mono_mask (hle p) (hy p)
  have hopt2 : inst.restrictedOptimalValue m₂ ≤ inst.restrictedTotalCost m₂ x := by
    rw [restrictedOptimalValue_def]; exact sInf_le ⟨x, hx, rfl⟩
  have hreal : inst.bfepTotalCost x ≤
      ((∑ p : Fin inst.numPeriods, inst.discountFactor ^ (p.1 + 1) *
        (inst.periodInvestCost x p + inst.maintCost p (x p).toRealVec +
          inst.operationalCost p (y p).toReal) : ℝ) : EReal) := by
    rw [bfepTotalCost_def, ereal_coe_finset_sum_as]
    refine ereal_sum_le_sum Finset.univ fun p _ ↦ ?_
    rw [periodOperCost_def, EReal.coe_mul, EReal.coe_add, EReal.coe_add, add_assoc]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_right (inst.operationalValue_le_cost (hy p).1) _) _)
      (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le _))
  have hbfep : inst.bfepOptimalValue ≤ inst.bfepTotalCost x := by
    rw [bfepOptimalValue_def]; exact sInf_le ⟨x, hx, rfl⟩
  exact ⟨hy2, hopt2, inst.restrictedTotalCost_mono_mask hle x, hbfep.trans hreal⟩

end ArcSelectionOpt

end BFEPInstance

/-! ### Non-Vacuity Witness for Algorithm 2 -/

/-- Non-vacuity witness for Algorithm 2 (`alg:arc_selection`): on a nontrivial 1-period,
2-interval depot-BEB instance, forbidding depot service arcs leaves the restricted problem
infeasible (`⊤`), whereas expanding to the active-arc mask `mFull = arcsOfVars y0.toReal` (also
LP2-feasible) strictly reduces the restricted optimal value to the exact BFEP optimum `2` and
preserves the warm-start `(xPlan, y0)` into Phase 4 (`⊤`). -/
theorem exists_arcSelection_strict_improvement_witness :
    ∃ (inst : BFEPInstance (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (hP : 0 < inst.numPeriods)
      (mEmpty mFull : Fin inst.numPeriods →
        DepotArcMask (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.batteryCap inst.numIntervals)
      (xPlan : StrategicPlan (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.numPeriods)
      (y0 : OperationalVars (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.batteryCap
        inst.numIntervals ℕ),
      mEmpty ≤ mFull ∧
      inst.IsStrategicFeasible xPlan ∧
      inst.IsLP2OperationalFeasible ⟨0, hP⟩ (xPlan ⟨0, hP⟩) y0.toReal ∧
      inst.IsRestrictedOperationalFeasible ⟨0, hP⟩ (xPlan ⟨0, hP⟩) (mFull ⟨0, hP⟩) y0 ∧
      inst.bfepOptimalValue = (2 : EReal) ∧
      inst.restrictedOptimalValue mFull = (2 : EReal) ∧
      inst.restrictedOptimalValue mEmpty = ⊤ ∧
      inst.restrictedOptimalValue mFull < inst.restrictedOptimalValue mEmpty := by
  let x0 : StrategicState (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { depotCharger := fun _ _ ↦ 1
      termCharger := fun _ ↦ 0
      depotBeb := fun _ _ ↦ 1
      onRouteBeb := fun _ ↦ 0
      convBus := fun _ ↦ 0 }
  let inst : BFEPInstance (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { numPeriods := 1
      numIntervals := 2
      numIntervals_pos := by decide
      batteryCap := fun _ ↦ 1
      batteryCap_pos := fun _ ↦ by decide
      terminalsOf := fun _ ↦ ∅
      fastSharing := 1
      fastSharing_pos := by norm_num
      chargeTime := fun _ _ _ _ _ ↦ 1
      chargeTime_pos := fun _ _ _ _ _ ↦ by decide
      demand := fun _ _ t ↦ if t = 0 then 1 else 0
      discountFactor := 1
      discountFactor_pos := by norm_num
      discountFactor_le_one := le_rfl
      initialState := x0
      investBudget := fun _ ↦ 0
      bebTarget := fun _ ↦ 1
      retireCap := fun _ ↦ 0
      depotCap := fun _ ↦ 1
      terminalCap := fun _ ↦ 0
      investCost := fun _ ↦ 0
      maintCost := fun _ ↦ 0
      maintCost_mono := fun _ _ _ _ ↦ le_rfl
      serviceCost := fun _ _ _ _ _ ↦ 1
      serviceCost_nonneg := fun _ _ _ _ _ ↦ by norm_num
      idleCost := fun _ _ _ _ _ ↦ 0
      idleCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
      chargeCost := fun _ _ _ _ _ _ _ ↦ 1
      chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ by norm_num
      onRouteCost := fun _ _ _ _ ↦ 1
      onRouteCost_nonneg := fun _ _ _ _ ↦ by norm_num
      convCost := fun _ _ _ ↦ 1
      convCost_nonneg := fun _ _ _ ↦ by norm_num }
  let y0 : OperationalVars (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.batteryCap
      inst.numIntervals ℕ :=
    { w := fun _ _ _ t ↦ if t = 0 then 1 else 0
      v := fun _ _ _ _ ↦ 0
      z := fun _ _ _ _ _ t ↦ if t = 1 then 1 else 0
      wTilde := fun _ _ _ ↦ 0
      wHat := fun _ _ ↦ 0 }
  let xPlan : StrategicPlan (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.numPeriods := fun _ ↦ x0
  let mEmpty : Fin inst.numPeriods →
      DepotArcMask (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.batteryCap inst.numIntervals :=
    fun _ ↦
      { wAllowed := fun _ _ ↦ ∅
        vAllowed := fun _ _ ↦ ∅
        zAllowed := fun _ _ _ _ ↦ ∅ }
  let mFull : Fin inst.numPeriods →
      DepotArcMask (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.batteryCap inst.numIntervals :=
    fun _ ↦ arcsOfVars y0.toReal
  have hP : 0 < inst.numPeriods := by decide
  have hle : mEmpty ≤ mFull :=
    fun _ ↦ ⟨fun _ _ ↦ Set.empty_subset _, fun _ _ ↦ Set.empty_subset _,
      fun _ _ _ _ ↦ Set.empty_subset _⟩
  have hprev : ∀ p : Fin inst.numPeriods, inst.prevState xPlan p = x0 := fun p ↦ by
    rw [BFEPInstance.prevState_def]; split_ifs <;> rfl
  have hx : inst.IsStrategicFeasible xPlan := by
    rw [BFEPInstance.isStrategicFeasible_iff]
    intro p
    refine ⟨?_, fun _ _ ↦ by rw [hprev p], fun _ ↦ by rw [hprev p],
      fun _ ↦ by rw [hprev p], by rw [hprev p], by rw [hprev p], ?_, ?_, ?_, ?_⟩
    · simp [BFEPInstance.periodInvestCost_apply, inst]
    · simp [xPlan, x0, inst]
    · simp [xPlan, x0, inst]
    · intro _; simp [xPlan, x0, inst]
    · intro _; simp [xPlan, x0, inst]
  have hz2_0 : (0 : ZMod 2) - 1 = 1 := by decide
  have hz2_1 : (1 : ZMod 2) - 1 = 0 := by decide
  have hz2_ne : (0 : ZMod 2) ≠ 1 := by decide
  have hy0 : inst.IsOperationalFeasible ⟨0, hP⟩ x0 y0 := by
    have ht_cases : ∀ t : ZMod 2, (t = 0 ∧ t - 1 = 1) ∨ (t = 1 ∧ t - 1 = 0) := by decide
    rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
    simp_rw [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z,
      OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
    refine ⟨fun _ _ t ↦ ?_, fun _ _ ↦ ?_, fun _ t ↦ ?_, fun _ _ t ↦ ?_,
      fun _ _ _ s hs1 hs2 ↦ by simp [inst] at hs2; omega,
      fun _ _ t ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ by simp [y0]⟩
    · rcases ht_cases t with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp only [y0, x0, inst, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, Finset.range_one, Nat.cast_zero, sub_zero,
          hz2_ne, ↓reduceIte]
        norm_num
      · simp only [y0, x0, inst, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, Finset.range_one, Nat.cast_zero, sub_zero,
          ↓reduceIte]
        norm_num
    · simp [BFEPInstance.routesOf_def, y0, x0]
    · fin_cases t <;> simp [y0, inst]
    · rcases ht_cases t with ⟨rfl, h1⟩ | ⟨rfl, _⟩
      · simp [y0, inst, h1]
      · simp [y0, inst, hz2_ne, hz2_ne.symm]
    · rcases ht_cases t with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp [y0, inst, hz2_ne, hz2_ne.symm]
      · simp [y0, inst]
    · simp only [y0, x0, inst, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, Finset.range_one, Nat.cast_zero,
        neg_zero, hz2_ne, ↓reduceIte, Finset.sum_const_zero]
      norm_num
    · simp [y0, x0, inst]
    · simp [y0, x0]
  have hy0_lp2 : inst.IsLP2OperationalFeasible ⟨0, hP⟩ (xPlan ⟨0, hP⟩) y0.toReal :=
    ⟨hy0.toLP, fun _ _ _ _ s _ hs ↦ absurd (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp s.2)) hs⟩
  have hresp : y0.RespectsMask (mFull ⟨0, hP⟩) := by
    have hr := respectsMask_arcsOfVars
      (y := y0.toReal) (fun r b s t ↦ by rw [OperationalVars.toReal_w]; exact Nat.cast_nonneg _)
      (fun r b s t ↦ by rw [OperationalVars.toReal_v]; exact Nat.cast_nonneg _)
      (fun r b i k s t ↦ by rw [OperationalVars.toReal_z]; exact Nat.cast_nonneg _)
    refine ⟨fun r b s t h ↦
        Nat.cast_eq_zero.mp ((y0.toReal_w r b s t).symm.trans (hr.1 r b s t h)),
      fun r b s t h ↦
        Nat.cast_eq_zero.mp ((y0.toReal_v r b s t).symm.trans (hr.2.1 r b s t h)),
      fun r b i k s t h ↦
        Nat.cast_eq_zero.mp ((y0.toReal_z r b i k s t).symm.trans (hr.2.2 r b i k s t h))⟩
  have hy0_rest : inst.IsRestrictedOperationalFeasible ⟨0, hP⟩ (xPlan ⟨0, hP⟩) (mFull ⟨0, hP⟩) y0 :=
    ⟨hy0, hresp⟩
  have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hcost0 : inst.operationalCost ⟨0, hP⟩ y0.toReal = 2 := by
    rw [BFEPInstance.operationalCost_apply]
    simp only [Fintype.sum_unique, Finset.sum_empty, add_zero, inst]
    have hsumw : ∑ t : ZMod 2, (1 : ℝ) * y0.toReal.w default default default t = 1 := by
      rw [hZ2, Finset.sum_pair hz2_ne]
      simp [y0, hz2_ne.symm]
    have hsumv : ∑ s : Fin 2, ∑ t : ZMod 2, (0 : ℝ) * y0.toReal.v default default s t = 0 := by
      simp
    have hsumz : ∑ t : ZMod 2,
        (1 : ℝ) * y0.toReal.z default default default default default t = 1 := by
      rw [hZ2, Finset.sum_pair hz2_ne]
      simp [y0, hz2_ne]
    have hsumh : ∑ t : ZMod 2, (1 : ℝ) * y0.toReal.wHat default t = 0 := by
      simp [y0]
    rw [hsumw, hsumv, hsumz, hsumh]
    norm_num
  have hdisc1 : inst.discountFactor = 1 := by rfl
  have hlb : ∀ x, inst.IsStrategicFeasible x → (2 : EReal) ≤ inst.bfepTotalCost x := by
    intro x hxs
    rw [BFEPInstance.bfepTotalCost_def]
    simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero, zero_add, pow_one, hdisc1,
      EReal.coe_one,
      one_mul, BFEPInstance.periodInvestCost_apply, BFEPInstance.periodOperCost_def]
    have hinv : inst.investCost 0 ((x 0).toRealVec - (inst.prevState x 0).toRealVec) = 0 := by
      simp [inst]
    have hmaint : inst.maintCost 0 (x 0).toRealVec = 0 := by simp [inst]
    rw [hinv, hmaint, EReal.coe_zero, zero_add, zero_add]
    rw [BFEPInstance.operationalValue_def]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    change ((2 : ℝ) : EReal) ≤ (inst.operationalCost 0 y.toReal : EReal)
    rw [EReal.coe_le_coe_iff]
    have hconv0 : (x 0).convBus 0 = 0 := by
      have hret := hxs.convBus_sum_le_retireCap 0
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, inst] at hret
      exact Nat.eq_zero_of_le_zero hret
    have hc := (BFEPInstance.isOperationalConstraints_def inst 0 (x 0) y.toReal) ▸
      ((inst.isOperationalFeasible_iff).mp hy)
    have hwHat0 : y.toReal.wHat 0 0 = 0 := by
      have h1 := hc.2.2.2.2.2.2.2.2.1 0 0
      rw [hconv0, Nat.cast_zero] at h1
      rw [OperationalVars.toReal_wHat] at h1 ⊢
      exact le_antisymm h1 (Nat.cast_nonneg _)
    have hw0 : 1 ≤ y.toReal.w 0 0 0 0 := by
      have hd := hc.2.2.1 0 0
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
        Finset.sum_empty, add_zero, inst] at hd
      rw [hwHat0, add_zero] at hd
      rw [ite_true, Nat.cast_one] at hd
      exact hd
    have hz_bal :
        (y.toReal.z 0 0 0 0 0 0 + y.toReal.v 0 0 0 0) +
          (y.toReal.z 0 0 0 0 0 1 + y.toReal.v 0 0 0 1) =
        (y.toReal.w 0 0 0 1 + y.toReal.v 0 0 0 1) +
          (y.toReal.w 0 0 0 0 + y.toReal.v 0 0 0 0) := by
      have h0 := hc.2.2.2.2.2.1 0 0 0
      have h1 := hc.2.2.2.2.2.1 0 0 1
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, inst] at h0 h1
      rw [hz2_0] at h0
      rw [hz2_1] at h1
      change y.toReal.z 0 0 0 0 0 0 + y.toReal.v 0 0 0 0 =
        y.toReal.w 0 0 0 1 + y.toReal.v 0 0 0 1 at h0
      change y.toReal.z 0 0 0 0 0 1 + y.toReal.v 0 0 0 1 =
        y.toReal.w 0 0 0 0 + y.toReal.v 0 0 0 0 at h1
      linarith
    have hw1_nonneg : 0 ≤ y.toReal.w 0 0 0 1 := by
      rw [OperationalVars.toReal_w]; exact Nat.cast_nonneg _
    have hcost_ge : 2 ≤ inst.operationalCost 0 y.toReal := by
      rw [BFEPInstance.operationalCost_apply]
      simp only [Fintype.sum_unique, Finset.sum_empty, add_zero, inst]
      have hw_sum : ∑ t : ZMod 2, (1 : ℝ) * y.toReal.w default default default t =
          y.toReal.w 0 0 0 0 + y.toReal.w 0 0 0 1 := by
        rw [hZ2, Finset.sum_pair hz2_ne]; simp [one_mul]
      have hz_sum : ∑ t : ZMod 2, (1 : ℝ) * y.toReal.z default default default default default t =
          y.toReal.z 0 0 0 0 0 0 + y.toReal.z 0 0 0 0 0 1 := by
        rw [hZ2, Finset.sum_pair hz2_ne]; simp [one_mul]
      have hv_sum : ∑ s : Fin 2, ∑ t : ZMod 2, (0 : ℝ) * y.toReal.v default default s t = 0 := by
        simp
      have hh_nonneg : 0 ≤ ∑ t : ZMod 2, (1 : ℝ) * y.toReal.wHat default t :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg zero_le_one
          (by rw [OperationalVars.toReal_wHat]; exact Nat.cast_nonneg _)
      rw [hw_sum, hz_sum, hv_sum, add_zero]
      linarith
    exact hcost_ge
  have hub_bfep : inst.bfepOptimalValue ≤ (2 : EReal) := by
    have hle_tot : inst.bfepTotalCost xPlan ≤ (2 : EReal) := by
      rw [BFEPInstance.bfepTotalCost_def]
      simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero, zero_add, pow_one, hdisc1,
        EReal.coe_one,
        one_mul, BFEPInstance.periodInvestCost_apply, BFEPInstance.periodOperCost_def]
      have hinv : inst.investCost 0 ((xPlan 0).toRealVec - (inst.prevState xPlan 0).toRealVec) =
          0 := by simp [inst]
      have hmaint : inst.maintCost 0 (xPlan 0).toRealVec = 0 := by simp [inst]
      rw [hinv, hmaint, EReal.coe_zero, zero_add, zero_add]
      change inst.operationalValue ⟨0, hP⟩ (xPlan ⟨0, hP⟩) ≤ ((2 : ℝ) : EReal)
      rw [← hcost0]
      exact inst.operationalValue_le_cost hy0
    have hopt_le : inst.bfepOptimalValue ≤ inst.bfepTotalCost xPlan := by
      rw [BFEPInstance.bfepOptimalValue_def]; exact sInf_le ⟨xPlan, hx, rfl⟩
    exact hopt_le.trans hle_tot
  have hlb_bfep : (2 : EReal) ≤ inst.bfepOptimalValue := by
    rw [BFEPInstance.bfepOptimalValue_def]
    refine le_sInf ?_
    rintro _ ⟨x, hxs, rfl⟩
    exact hlb x hxs
  have hbfep_eq : inst.bfepOptimalValue = (2 : EReal) := le_antisymm hub_bfep hlb_bfep
  have hub_full : inst.restrictedOptimalValue mFull ≤ (2 : EReal) := by
    have hle_tot : inst.restrictedTotalCost mFull xPlan ≤ (2 : EReal) := by
      rw [BFEPInstance.restrictedTotalCost_def]
      simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero, zero_add, pow_one, hdisc1,
        EReal.coe_one,
        one_mul, BFEPInstance.periodInvestCost_apply]
      have hinv : inst.investCost 0 ((xPlan 0).toRealVec - (inst.prevState xPlan 0).toRealVec) =
          0 := by simp [inst]
      have hmaint : inst.maintCost 0 (xPlan 0).toRealVec = 0 := by simp [inst]
      rw [hinv, hmaint, EReal.coe_zero, zero_add, zero_add]
      change inst.restrictedOperationalValue ⟨0, hP⟩ (xPlan ⟨0, hP⟩) (mFull ⟨0, hP⟩) ≤
        ((2 : ℝ) : EReal)
      rw [← hcost0]
      exact inst.restrictedOperationalValue_le_cost hy0_rest
    have hopt_le : inst.restrictedOptimalValue mFull ≤ inst.restrictedTotalCost mFull xPlan := by
      rw [BFEPInstance.restrictedOptimalValue_def]; exact sInf_le ⟨xPlan, hx, rfl⟩
    exact hopt_le.trans hle_tot
  have hfull_eq : inst.restrictedOptimalValue mFull = (2 : EReal) :=
    le_antisymm hub_full (hbfep_eq ▸ inst.bfepOptimalValue_le_restrictedOptimalValue mFull)
  have hemp_val : ∀ x, inst.IsStrategicFeasible x → inst.restrictedTotalCost mEmpty x = ⊤ := by
    intro x hxs
    have hno : ¬ ∃ y, inst.IsRestrictedOperationalFeasible ⟨0, hP⟩ (x ⟨0, hP⟩) (mEmpty ⟨0, hP⟩) y :=
      by
        rintro ⟨y, hy, hrespEmpty⟩
        have hwz : y.w 0 0 0 0 = 0 := hrespEmpty.1 0 0 0 0 (fun h ↦ h)
        have hconv0 : (x ⟨0, hP⟩).convBus 0 = 0 := by
          have hret := hxs.convBus_sum_le_retireCap ⟨0, hP⟩
          simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, inst] at hret
          exact Nat.eq_zero_of_le_zero hret
        have hc := (BFEPInstance.isOperationalConstraints_def inst ⟨0, hP⟩ (x ⟨0, hP⟩) y.toReal) ▸
          ((inst.isOperationalFeasible_iff).mp hy)
        have hwHat0 : y.toReal.wHat 0 0 = 0 := by
          have h1 := hc.2.2.2.2.2.2.2.2.1 0 0
          rw [hconv0, Nat.cast_zero] at h1
          rw [OperationalVars.toReal_wHat] at h1 ⊢
          exact le_antisymm h1 (Nat.cast_nonneg _)
        have hd := hc.2.2.1 0 0
        simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
          Finset.sum_empty, add_zero, inst] at hd
        have hw0_pos : 1 ≤ y.w 0 0 0 0 := by
          rw [hwHat0, add_zero, OperationalVars.toReal_w, ite_true, Nat.cast_one] at hd
          exact_mod_cast hd
        omega
    have hrov : inst.restrictedOperationalValue ⟨0, hP⟩ (x ⟨0, hP⟩) (mEmpty ⟨0, hP⟩) = ⊤ := by
      rw [BFEPInstance.restrictedOperationalValue_def]
      have hs : {y | inst.IsRestrictedOperationalFeasible ⟨0, hP⟩ (x ⟨0, hP⟩) (mEmpty ⟨0, hP⟩) y} =
          ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hno ⟨y, hy⟩
      rw [hs, Set.image_empty, sInf_empty]
    rw [BFEPInstance.restrictedTotalCost_def]
    simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero, zero_add, pow_one, hdisc1,
      EReal.coe_one,
      one_mul, BFEPInstance.periodInvestCost_apply]
    have hinv : inst.investCost 0 ((x 0).toRealVec - (inst.prevState x 0).toRealVec) = 0 := by
      simp [inst]
    have hmaint : inst.maintCost 0 (x 0).toRealVec = 0 := by simp [inst]
    rw [hinv, hmaint, EReal.coe_zero, zero_add, zero_add]
    exact hrov
  have hemp_eq : inst.restrictedOptimalValue mEmpty = ⊤ := by
    rw [BFEPInstance.restrictedOptimalValue_def]
    refine eq_top_iff.mpr (le_sInf ?_)
    rintro _ ⟨x, hxs, rfl⟩
    rw [hemp_val x hxs]
  have hlt : inst.restrictedOptimalValue mFull < inst.restrictedOptimalValue mEmpty := by
    rw [hfull_eq, hemp_eq]; exact EReal.coe_lt_top 2
  exact ⟨inst, hP, mEmpty, mFull, xPlan, y0, hle, hx, hy0_lp2, hy0_rest, hbfep_eq, hfull_eq,
    hemp_eq, hlt⟩

end Papers.arxiv_2508_05863

