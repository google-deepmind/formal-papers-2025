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

public import Papers.arxiv_2508_05863.Decomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strengthened Monotone Feasibility Cuts and Sparse Indicator Pools

Formalizes Section 4.2.4 (`main_revision_arxiv.tex:581-603`) and Appendix Sec. 4
(`main_revision_arxiv.tex:1088-1090`) of Legault, Cabral, and Sun (`arXiv:2508.05863v3`) under
standard Lean axioms:

- **Strengthened monotone feasibility cuts (eqs. (18)–(20))**:
  - Single-route unlinked fleet-assignment subproblem (`IsFleetAssignmentFeasible`) and cut
    `(18)` (`feasCutSR`, `feasCutSR_sound`, with `feasCutSR_empty_terminals_counterexample`
    showing the terminal-connectivity hypothesis `(inst.terminalsOf r).Nonempty` is needed for
    depot-only routes `\mathcal{J}(r) = ∅`).
  - Aggregate-depot operational relaxation (`aggregateDepotInst`, `aggregateDepotMinChargers`)
    and multi-route cut `(19)` (`feasCutMR`, `feasCutMR_sound`).
  - Generic monotone feasibility cut `(20)` (`feasCutGen`, `feasCutGen_sound`), the strict
    dominance hierarchy `(18) ⇒ (19) ⇒ (20)` (`feasCutSR_imp_feasCutMR`,
    `feasCutMR_imp_feasCutGen`), and strictness witnesses.
- **Sparse indicator pool encoding (`main_revision_arxiv.tex:1088-1090`)**: soundness and
  exactness of shared binary indicator pools `a_{plk}` for disjunctive feasibility cuts `(20)`
  and optimality cuts `(7b)`.

## Main declarations

- `feasCutSR`, `feasCutMR`, `feasCutGen`, `feasCutSR_imp_feasCutMR`, `feasCutMR_imp_feasCutGen`,
  `feasCutSR_strict_lt_feasCutMR`, `feasCutMR_strict_lt_feasCutGen`.
- `BFEPInstance.IsFleetAssignmentFeasible`, `BFEPInstance.feasCutSR_sound`,
  `feasCutSR_empty_terminals_counterexample`,
  `BFEPInstance.aggregateDepotInst`, `BFEPInstance.aggregateDepotState`,
  `BFEPInstance.IsAggregateDepotFeasible`, `BFEPInstance.aggregateDepotMinChargers`,
  `BFEPInstance.feasCutMR_sound`, `BFEPInstance.feasCutMR_sound_of_sum_lt`,
  `BFEPInstance.feasCutGen_sound`.
- `sparseIndicator_le_ind`, `sparseIndicator_le_ind_nat`,
  `feasCut_of_one_le_sparseIndicatorSum`, `one_le_indSum_iff_not_le`,
  `monotoneOptCut_of_sparseIndicatorSum`, `monotoneOptCutReal_iff_indSum`.

## Source correspondence

- `main_revision_arxiv.tex:581-603`: monotone feasibility
  cuts `(18)–(20)` and dominance `(18) ⇒ (19) ⇒ (20)`.
- `main_revision_arxiv.tex:1088-1090`: sparse
  binary indicator pool encoding for optimality cuts `(7b)` and
  feasibility cuts `(18)–(20)`.
- `main_revision_arxiv.tex:296` (`\mathcal{J}(r)`): terminal-connectivity set for route `r` and
  justification of `(inst.terminalsOf r).Nonempty` in `feasCutSR_sound`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

/-! ### Private Cyclic-Shift, Sum-Swap, and Numeric Helpers -/

section Helpers

private lemma zmod_sum_range_sub_step {T : ℕ} (f : ZMod T → ℝ) (δ : ℕ)
    (t : ZMod T) :
    ((∑ l ∈ Finset.range δ, f (t - ((l : ℕ) : ZMod T))) -
      (∑ l ∈ Finset.range δ, f ((t - 1) - ((l : ℕ) : ZMod T)))) +
      f (t - ((δ : ℕ) : ZMod T)) = f t := by
  induction δ with
  | zero => simp
  | succ d _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hmid :
        ∑ l ∈ Finset.range d, f (t - (((l + 1 : ℕ) : ZMod T))) =
          ∑ l ∈ Finset.range d, f ((t - 1) - ((l : ℕ) : ZMod T)) :=
      Finset.sum_congr rfl fun l _ ↦ by congr 1; push_cast; ring
    have hlast : (t - 1) - ((d : ℕ) : ZMod T) = t - (((d + 1 : ℕ) : ZMod T)) := by
      push_cast; ring
    rw [hmid, hlast]
    simp only [Nat.cast_zero, sub_zero]
    ring

private lemma zmod_sum_range_split {T : ℕ} (f : ZMod T → ℝ)
    {κ₀ κ : ℕ} (hle : κ₀ ≤ κ) :
    (∑ l ∈ Finset.range (κ - κ₀), f (-((l : ℕ) : ZMod T))) +
      (∑ l ∈ Finset.range κ₀, f (-((l : ℕ) : ZMod T) - ((κ - κ₀ : ℕ) : ZMod T))) =
      ∑ l ∈ Finset.range κ, f (-((l : ℕ) : ZMod T)) := by
  have hadd : (κ - κ₀) + κ₀ = κ := Nat.sub_add_cancel hle
  calc
    (∑ l ∈ Finset.range (κ - κ₀), f (-((l : ℕ) : ZMod T))) +
        ∑ l ∈ Finset.range κ₀, f (-((l : ℕ) : ZMod T) - ((κ - κ₀ : ℕ) : ZMod T))
      = (∑ l ∈ Finset.range (κ - κ₀), f (-((l : ℕ) : ZMod T))) +
          ∑ l ∈ Finset.range κ₀, f (-(((κ - κ₀ + l : ℕ) : ZMod T))) := by
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1; push_cast; ring
    _ = ∑ l ∈ Finset.range ((κ - κ₀) + κ₀), f (-((l : ℕ) : ZMod T)) :=
        (Finset.sum_range_add (fun l ↦ f (-((l : ℕ) : ZMod T))) (κ - κ₀) κ₀).symm
    _ = _ := by rw [hadd]

private lemma zmod_sum_range_shift_le {T : ℕ} {f : ZMod T → ℝ}
    (hf : ∀ u, 0 ≤ f u) (t : ZMod T) {κ₀ κ : ℕ} (hle : κ₀ ≤ κ) :
    ∑ l ∈ Finset.range κ₀, f ((t - ((l : ℕ) : ZMod T)) - ((κ - κ₀ : ℕ) : ZMod T)) ≤
      ∑ m ∈ Finset.range κ, f (t - ((m : ℕ) : ZMod T)) := by
  have hadd : (κ - κ₀) + κ₀ = κ := Nat.sub_add_cancel hle
  have hrew :
      (∑ l ∈ Finset.range κ₀, f ((t - ((l : ℕ) : ZMod T)) - ((κ - κ₀ : ℕ) : ZMod T))) =
        ∑ l ∈ Finset.range κ₀, f (t - (((κ - κ₀ + l : ℕ) : ZMod T))) :=
    Finset.sum_congr rfl fun l _ ↦ by congr 1; push_cast; ring
  have hsplit : ∑ m ∈ Finset.range κ, f (t - ((m : ℕ) : ZMod T)) =
      (∑ m ∈ Finset.range (κ - κ₀), f (t - ((m : ℕ) : ZMod T))) +
        ∑ l ∈ Finset.range κ₀, f (t - (((κ - κ₀ + l : ℕ) : ZMod T))) := by
    conv_lhs => rw [← hadd]
    exact Finset.sum_range_add (fun l ↦ f (t - ((l : ℕ) : ZMod T))) (κ - κ₀) κ₀
  rw [hrew, hsplit]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun m _ ↦ hf _)

private lemma exists_nat_mul_ge (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, a ≤ r * (n : ℝ) := by
  refine ⟨Nat.ceil (a / r), ?_⟩
  have hle : a / r ≤ (Nat.ceil (a / r) : ℝ) := Nat.le_ceil _
  exact ((div_le_iff₀ hr).mp hle).trans_eq (mul_comm _ _)

private lemma sum_ik_swap_brs {I K B R : Type*} [Fintype I] [Fintype K] [Fintype B] [Fintype R]
    (cap : B → ℕ) (f : I → K → (b : B) → R → Fin (cap b) → ℝ) :
    (∑ b : B, ∑ r : R, ∑ s : Fin (cap b), ∑ i : I, ∑ k : K, f i k b r s) =
      ∑ i : I, ∑ k : K, ∑ b : B, ∑ r : R, ∑ s : Fin (cap b), f i k b r s := by
  have h1 : ∀ b : B, ∀ r : R,
      (∑ s : Fin (cap b), ∑ i : I, ∑ k : K, f i k b r s) =
        ∑ i : I, ∑ k : K, ∑ s : Fin (cap b), f i k b r s := fun b r ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ b : B,
      (∑ r : R, ∑ i : I, ∑ k : K, ∑ s : Fin (cap b), f i k b r s) =
        ∑ i : I, ∑ k : K, ∑ r : R, ∑ s : Fin (cap b), f i k b r s := fun b ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end Helpers

/-! ### Strengthened Monotone Feasibility Cuts (Eqs. (18)–(20)) -/

section MonotoneFeasCuts

/-- Single-route monotone feasibility cut (18) (Eq. `(18)`, `main_revision_arxiv.tex:587-589`). -/
def feasCutSR {R B I J K : Type*} (r : R) (xp' xp : StrategicState R B I J K) : Prop :=
  ¬ ((∀ b : B, xp.depotBeb r b ≤ xp'.depotBeb r b) ∧
      xp.onRouteBeb r + xp.convBus r ≤ xp'.onRouteBeb r + xp'.convBus r)

lemma feasCutSR_def {R B I J K : Type*} (r : R) (xp' xp : StrategicState R B I J K) :
    feasCutSR r xp' xp =
      (¬ ((∀ b : B, xp.depotBeb r b ≤ xp'.depotBeb r b) ∧
          xp.onRouteBeb r + xp.convBus r ≤ xp'.onRouteBeb r + xp'.convBus r)) := by rfl

lemma feasCutSR_iff {R B I J K : Type*} {r : R} {xp' xp : StrategicState R B I J K} :
    feasCutSR r xp' xp ↔
      ¬ ((∀ b : B, xp.depotBeb r b ≤ xp'.depotBeb r b) ∧
          xp.onRouteBeb r + xp.convBus r ≤ xp'.onRouteBeb r + xp'.convBus r) := Iff.rfl

/-- Multi-route aggregate-depot monotone feasibility cut (19) (Eq. `(19)`,
`main_revision_arxiv.tex:593-595`). -/
def feasCutMR {R B I J K : Type*} [Fintype I] [Fintype K]
    (xp' : StrategicState R B I J K) (chiLB : ℕ) (xp : StrategicState R B I J K) : Prop :=
  ¬ ((∀ r b, xp.depotBeb r b ≤ xp'.depotBeb r b) ∧
      (∀ r, xp.onRouteBeb r ≤ xp'.onRouteBeb r) ∧
      (∀ r, xp.convBus r ≤ xp'.convBus r) ∧
      (∀ j, xp.termCharger j ≤ xp'.termCharger j) ∧
      ∑ i : I, ∑ k : K, xp.depotCharger i k ≤ chiLB - 1)

lemma feasCutMR_def {R B I J K : Type*} [Fintype I] [Fintype K]
    (xp' : StrategicState R B I J K) (chiLB : ℕ) (xp : StrategicState R B I J K) :
    feasCutMR xp' chiLB xp =
      (¬ ((∀ r b, xp.depotBeb r b ≤ xp'.depotBeb r b) ∧
          (∀ r, xp.onRouteBeb r ≤ xp'.onRouteBeb r) ∧
          (∀ r, xp.convBus r ≤ xp'.convBus r) ∧
          (∀ j, xp.termCharger j ≤ xp'.termCharger j) ∧
          ∑ i : I, ∑ k : K, xp.depotCharger i k ≤ chiLB - 1)) := by rfl

lemma feasCutMR_iff {R B I J K : Type*} [Fintype I] [Fintype K]
    {xp' : StrategicState R B I J K} {chiLB : ℕ} {xp : StrategicState R B I J K} :
    feasCutMR xp' chiLB xp ↔
      ¬ ((∀ r b, xp.depotBeb r b ≤ xp'.depotBeb r b) ∧
          (∀ r, xp.onRouteBeb r ≤ xp'.onRouteBeb r) ∧
          (∀ r, xp.convBus r ≤ xp'.convBus r) ∧
          (∀ j, xp.termCharger j ≤ xp'.termCharger j) ∧
          ∑ i : I, ∑ k : K, xp.depotCharger i k ≤ chiLB - 1) := Iff.rfl

/-- Generic monotone feasibility cut (20) (Eq. `(20)`, `main_revision_arxiv.tex:599-601`). -/
def feasCutGen {R B I J K : Type*} (xp' xp : StrategicState R B I J K) : Prop :=
  ¬ (xp ≤ xp')

lemma feasCutGen_def {R B I J K : Type*} (xp' xp : StrategicState R B I J K) :
    feasCutGen xp' xp = ¬ (xp ≤ xp') := by rfl

@[simp] lemma feasCutGen_iff {R B I J K : Type*} {xp' xp : StrategicState R B I J K} :
    feasCutGen xp' xp ↔ ¬ (xp ≤ xp') := Iff.rfl

/-- Dominance `(18) ⇒ (19)` for every route `r : R` (`main_revision_arxiv.tex:603`). -/
theorem feasCutSR_imp_feasCutMR {R B I J K : Type*} [Fintype I] [Fintype K]
    (r : R) {xp' xp : StrategicState R B I J K} {chiLB : ℕ}
    (h : feasCutSR r xp' xp) : feasCutMR xp' chiLB xp := by
  intro ⟨hdep, honr, hconv, _, _⟩
  exact h ⟨fun b ↦ hdep r b, Nat.add_le_add (honr r) (hconv r)⟩

/-- Dominance `(19) ⇒ (20)` whenever `∑ i k, xp'.depotCharger i k < chiLB`
(`main_revision_arxiv.tex:603`). -/
theorem feasCutMR_imp_feasCutGen {R B I J K : Type*} [Fintype I] [Fintype K]
    {xp' xp : StrategicState R B I J K} {chiLB : ℕ}
    (hLB : ∑ i : I, ∑ k : K, xp'.depotCharger i k < chiLB)
    (h : feasCutMR xp' chiLB xp) : feasCutGen xp' xp := by
  intro hle
  rw [strategicState_le_iff] at hle
  have hsum : ∑ i : I, ∑ k : K, xp.depotCharger i k ≤ chiLB - 1 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hle.1 i k).trans (by omega)
  exact h ⟨hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2, hle.2.1, hsum⟩

/-- Strictness witness for `(18) ⊂ (19)`: increasing `depotCharger` above `chiLB - 1` satisfies
`feasCutMR` and `feasCutGen` while failing `feasCutSR`. -/
theorem feasCutSR_strict_lt_feasCutMR :
    ∃ (xp' xp : StrategicState Unit Unit Unit Unit Unit) (chiLB : ℕ),
      xp'.depotCharger () () < chiLB ∧ feasCutMR xp' chiLB xp ∧ ¬ feasCutSR () xp' xp := by
  let xp' : StrategicState Unit Unit Unit Unit Unit :=
    { depotCharger := fun _ _ ↦ 0, termCharger := fun _ ↦ 0, depotBeb := fun _ _ ↦ 0,
      onRouteBeb := fun _ ↦ 1, convBus := fun _ ↦ 0 }
  let xp : StrategicState Unit Unit Unit Unit Unit :=
    { depotCharger := fun _ _ ↦ 1, termCharger := fun _ ↦ 0, depotBeb := fun _ _ ↦ 0,
      onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 1 }
  refine ⟨xp', xp, 1, by simp [xp'], ?_, ?_⟩
  · intro ⟨_, _, _, _, hsum⟩; simp [xp] at hsum
  · simp [feasCutSR_iff, xp, xp']

/-- Strictness witness for `(19) ⊂ (20)`: reallocating depot chargers across depots `Fin 2`
while keeping the aggregate total below `chiLB` satisfies `feasCutGen` while failing `feasCutMR`. -/
theorem feasCutMR_strict_lt_feasCutGen :
    ∃ (xp' xp : StrategicState Unit Unit (Fin 2) Unit Unit) (chiLB : ℕ),
      (∑ i : Fin 2, ∑ _ : Unit, xp'.depotCharger i ()) < chiLB ∧
      feasCutGen xp' xp ∧ ¬ feasCutMR xp' chiLB xp := by
  let xp' : StrategicState Unit Unit (Fin 2) Unit Unit :=
    { depotCharger := fun i _ ↦ if i = 0 then 1 else 0, termCharger := fun _ ↦ 0,
      depotBeb := fun _ _ ↦ 0, onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 0 }
  let xp : StrategicState Unit Unit (Fin 2) Unit Unit :=
    { depotCharger := fun i _ ↦ if i = 1 then 1 else 0, termCharger := fun _ ↦ 0,
      depotBeb := fun _ _ ↦ 0, onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 0 }
  refine ⟨xp', xp, 2, by simp [xp'], ?_, ?_⟩
  · intro hle
    rw [strategicState_le_iff] at hle
    have h1 := hle.1 1 (); simp [xp, xp'] at h1
  · simp [feasCutMR_iff, xp, xp']

end MonotoneFeasCuts

namespace BFEPInstance

section MonotoneFeasSoundness

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Unlinked single-route fleet-assignment feasible set `Y_{pr}(\eta'_{pr})`
(`main_revision_arxiv.tex:585`), relaxing the charging-capacity linking constraints `(3b)`
(`(2b)–(2c)`). -/
def IsFleetAssignmentFeasible (p : Fin inst.numPeriods) (r : R)
    (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  ∀ rrow : OpRouteRow B J inst.batteryCap inst.numIntervals,
    (inst.routeMat r *ᵥ y.toReal.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow

lemma isFleetAssignmentFeasible_def (p : Fin inst.numPeriods) (r : R)
    (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsFleetAssignmentFeasible p r xp y =
      (∀ rrow : OpRouteRow B J inst.batteryCap inst.numIntervals,
        (inst.routeMat r *ᵥ y.toReal.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow) := by rfl

lemma isFleetAssignmentFeasible_iff {p : Fin inst.numPeriods} {r : R}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ} :
    inst.IsFleetAssignmentFeasible p r xp y ↔
      ∀ rrow : OpRouteRow B J inst.batteryCap inst.numIntervals,
        (inst.routeMat r *ᵥ y.toReal.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow := Iff.rfl

private lemma routeRHS_eq_of_route_state {p : Fin inst.numPeriods} {r : R}
    {x₁ x₂ : StrategicState R B I J K}
    (hdep : ∀ b, x₁.depotBeb r b = x₂.depotBeb r b)
    (honr : x₁.onRouteBeb r = x₂.onRouteBeb r)
    (hconv : x₁.convBus r = x₂.convBus r) :
    inst.routeRHS p x₁ r = inst.routeRHS p x₂ r := by
  ext rrow; cases rrow <;> simp [routeRHS_def, hdep, honr, hconv]

/-- Soundness of the single-route monotone feasibility cut (18) (`feasCutSR`): assuming route `r`
is connected to at least one terminal `(inst.terminalsOf r).Nonempty` so on-route and conventional
capacities can be traded, infeasibility of `Y_{pr}(\eta'_{pr})` cuts off every operationally
feasible `xp`. -/
theorem feasCutSR_sound {p : Fin inst.numPeriods} {r : R}
    (hterm : (inst.terminalsOf r).Nonempty) {xp' xp : StrategicState R B I J K}
    (hinfeas : ¬ ∃ y, inst.IsFleetAssignmentFeasible p r xp' y)
    (hfeas : ∃ y, inst.IsOperationalFeasible p xp y) :
    feasCutSR r xp' xp := by
  intro ⟨hdep, hsum⟩
  obtain ⟨y, hy⟩ := hfeas
  obtain ⟨j₀, hj₀⟩ := hterm
  have hc := (isOperationalConstraints_def inst p xp y.toReal) ▸
    ((inst.isOperationalFeasible_iff).mp hy)
  let capSum : R → ZMod inst.numIntervals → ℕ := fun r' t ↦
    (∑ j ∈ inst.terminalsOf r', y.wTilde r' j t) + y.wHat r' t
  let wTilde' : R → J → ZMod inst.numIntervals → ℕ := fun r' j t ↦
    if r' = r then (if j = j₀ then min (capSum r t) (xp'.onRouteBeb r) else 0) else y.wTilde r' j t
  let wHat' : R → ZMod inst.numIntervals → ℕ := fun r' t ↦
    if r' = r then capSum r t - min (capSum r t) (xp'.onRouteBeb r) else y.wHat r' t
  let y' : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ :=
    { w := y.w, v := y.v, z := y.z, wTilde := wTilde', wHat := wHat' }
  choose tcBig htcBig using fun j ↦
    exists_nat_mul_ge
      (∑ r' ∈ inst.routesOf j,
        (((Finset.univ : Finset (ZMod inst.numIntervals)).sup fun t ↦ y'.wTilde r' j t : ℕ) : ℝ))
      inst.fastSharing_pos
  let dcBig : I → K → ℕ := fun i k ↦
    Finset.univ.sup fun t : ZMod inst.numIntervals ↦
      ∑ b : B, ∑ r' : R, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r' b i k s),
          y'.z r' b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))
  let xpMod : StrategicState R B I J K :=
    { depotCharger := dcBig
      termCharger := tcBig
      depotBeb := fun r' ↦ if r' = r then xp'.depotBeb r else xp.depotBeb r'
      onRouteBeb := fun r' ↦ if r' = r then xp'.onRouteBeb r else xp.onRouteBeb r'
      convBus := fun r' ↦ if r' = r then xp'.convBus r else xp.convBus r' }
  have hyw : ∀ r' b s t, y'.toReal.w r' b s t = y.toReal.w r' b s t := fun _ _ _ _ ↦ by
    rw [OperationalVars.toReal_w, OperationalVars.toReal_w]
  have hyv : ∀ r' b s t, y'.toReal.v r' b s t = y.toReal.v r' b s t := fun _ _ _ _ ↦ by
    rw [OperationalVars.toReal_v, OperationalVars.toReal_v]
  have hyz : ∀ r' b i k s t, y'.toReal.z r' b i k s t = y.toReal.z r' b i k s t :=
    fun _ _ _ _ _ _ ↦ by rw [OperationalVars.toReal_z, OperationalVars.toReal_z]
  have hModFeas : inst.IsOperationalFeasible p xpMod y' := by
    rw [isOperationalFeasible_iff, isOperationalConstraints_def]
    refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_, fun r' t ↦ ?_, fun r' b t ↦ ?_,
      fun r' b t s hs1 hs2 ↦ ?_, fun r' b t ↦ ?_, fun r' b ↦ ?_, fun r' t ↦ ?_,
      fun r' t ↦ ?_, fun r' j hj t ↦ ?_⟩
    · have hle : ∑ b : B, ∑ r' : R, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r' b i k s),
            y'.z r' b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤ dcBig i k :=
        Finset.le_sup (f := fun t' : ZMod inst.numIntervals ↦
          ∑ b : B, ∑ r' : R, ∑ s : Fin (inst.batteryCap b),
            ∑ l ∈ Finset.range (inst.chargeTime r' b i k s),
              y'.z r' b i k s (t' - ((l : ℕ) : ZMod inst.numIntervals))) (Finset.mem_univ t)
      have hcast : ∑ b : B, ∑ r' : R, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r' b i k s),
            y'.toReal.z r' b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤
          ((xpMod.depotCharger i k : ℕ) : ℝ) := by
        simp_rw [OperationalVars.toReal_z]
        exact_mod_cast hle
      exact hcast
    · have hle1 : ∑ r' ∈ inst.routesOf j, y'.toReal.wTilde r' j t ≤
          ∑ r' ∈ inst.routesOf j,
            (((Finset.univ : Finset (ZMod inst.numIntervals)).sup
              fun t' ↦ y'.wTilde r' j t' : ℕ) : ℝ) :=
        Finset.sum_le_sum fun r' _ ↦ by
          rw [OperationalVars.toReal_wTilde]
          exact Nat.cast_le.mpr
            (Finset.le_sup (f := fun t' ↦ y'.wTilde r' j t') (Finset.mem_univ t))
      exact hle1.trans (htcBig j)
    · by_cases hr : r' = r
      · subst hr
        have hwt : ∑ j ∈ inst.terminalsOf r', y'.toReal.wTilde r' j t =
            ((min (capSum r' t) (xp'.onRouteBeb r') : ℕ) : ℝ) := by
          simp_rw [OperationalVars.toReal_wTilde]
          rw [Finset.sum_eq_single j₀ (fun _ _ hne ↦ by simp [y', wTilde', hne])
            (fun h ↦ absurd hj₀ h)]
          simp [y', wTilde']
        have hwh : y'.toReal.wHat r' t =
            ((capSum r' t - min (capSum r' t) (xp'.onRouteBeb r') : ℕ) : ℝ) := by
          rw [OperationalVars.toReal_wHat]; simp [y', wHat']
        have hsumNat : min (capSum r' t) (xp'.onRouteBeb r') +
            (capSum r' t - min (capSum r' t) (xp'.onRouteBeb r')) = capSum r' t := by omega
        have hd := hc.2.2.1 r' t
        simp_rw [OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat, add_assoc,
          ← Nat.cast_sum, ← Nat.cast_add] at hd
        simp_rw [hyw]
        rw [add_assoc, hwt, hwh, ← Nat.cast_add, hsumNat]
        exact hd
      · have hd := hc.2.2.1 r' t
        have hwti : ∀ j, y'.toReal.wTilde r' j t = y.toReal.wTilde r' j t := fun j ↦ by
          rw [OperationalVars.toReal_wTilde, OperationalVars.toReal_wTilde]; simp [y', wTilde', hr]
        have hwha : y'.toReal.wHat r' t = y.toReal.wHat r' t := by
          rw [OperationalVars.toReal_wHat, OperationalVars.toReal_wHat]; simp [y', wHat', hr]
        simp_rw [hyw, hwti, hwha]
        exact hd
    · simp only [hyw, hyv, hyz]; exact hc.2.2.2.1 r' b t
    · simp only [hyw, hyv, hyz]; exact hc.2.2.2.2.1 r' b t s hs1 hs2
    · simp only [hyw, hyv, hyz]; exact hc.2.2.2.2.2.1 r' b t
    · simp only [hyw, hyv, hyz]
      by_cases hr : r' = r
      · subst hr
        exact (hc.2.2.2.2.2.2.1 r' b).trans (by simp [xpMod, Nat.cast_le.mpr (hdep b)])
      · simpa [xpMod, hr] using hc.2.2.2.2.2.2.1 r' b
    · by_cases hr : r' = r
      · subst hr
        have hwt : ∑ j ∈ inst.terminalsOf r', y'.toReal.wTilde r' j t =
            ((min (capSum r' t) (xp'.onRouteBeb r') : ℕ) : ℝ) := by
          simp_rw [OperationalVars.toReal_wTilde]
          rw [Finset.sum_eq_single j₀ (fun _ _ hne ↦ by simp [y', wTilde', hne])
            (fun h ↦ absurd hj₀ h)]
          simp [y', wTilde']
        rw [hwt]; simp only [xpMod, ↓reduceIte]
        exact Nat.cast_le.mpr (min_le_right _ _)
      · have hwti : ∀ j, y'.toReal.wTilde r' j t = y.toReal.wTilde r' j t := fun j ↦ by
          rw [OperationalVars.toReal_wTilde, OperationalVars.toReal_wTilde]; simp [y', wTilde', hr]
        rw [show xpMod.onRouteBeb r' = xp.onRouteBeb r' from
          ite_eq_right_iff.mpr fun h ↦ absurd h hr]
        simp_rw [hwti]
        exact hc.2.2.2.2.2.2.2.1 r' t
    · by_cases hr : r' = r
      · subst hr
        have hwt := hc.2.2.2.2.2.2.2.1 r' t
        have hwh := hc.2.2.2.2.2.2.2.2.1 r' t
        simp_rw [OperationalVars.toReal_wTilde] at hwt
        simp_rw [OperationalVars.toReal_wHat] at hwh
        have h1 : ∑ j ∈ inst.terminalsOf r', y.wTilde r' j t ≤ xp.onRouteBeb r' := by
          exact_mod_cast (by simpa [Nat.cast_sum] using hwt :
            ((∑ j ∈ inst.terminalsOf r', y.wTilde r' j t : ℕ) : ℝ) ≤ (xp.onRouteBeb r' : ℝ))
        have h2 : y.wHat r' t ≤ xp.convBus r' := by exact_mod_cast hwh
        have hcap_le : capSum r' t ≤ xp'.onRouteBeb r' + xp'.convBus r' :=
          (Nat.add_le_add h1 h2).trans hsum
        rw [OperationalVars.toReal_wHat]
        simp only [y', wHat', xpMod, ↓reduceIte]
        exact Nat.cast_le.mpr (by omega)
      · have hwha : y'.toReal.wHat r' t = y.toReal.wHat r' t := by
          rw [OperationalVars.toReal_wHat, OperationalVars.toReal_wHat]; simp [y', wHat', hr]
        rw [show xpMod.convBus r' = xp.convBus r' from
          ite_eq_right_iff.mpr fun h ↦ absurd h hr, hwha]
        exact hc.2.2.2.2.2.2.2.2.1 r' t
    · rw [OperationalVars.toReal_wTilde]
      by_cases hr : r' = r
      · subst hr
        have hne : j ≠ j₀ := fun h ↦ hj (h ▸ hj₀)
        simp [y', wTilde', hne]
      · have h0 := hc.2.2.2.2.2.2.2.2.2 r' j hj t
        rw [OperationalVars.toReal_wTilde] at h0
        simp only [y', wTilde', hr, ↓reduceIte]
        exact h0
  have hSR := ((inst.isSingleRouteFeasible_iff).mp (hModFeas.toSingleRoute r)).2
  have hRHS := inst.routeRHS_eq_of_route_state (p := p) (r := r) (x₁ := xpMod) (x₂ := xp')
    (fun b ↦ by simp [xpMod]) (by simp [xpMod]) (by simp [xpMod])
  exact hinfeas ⟨y', fun rrow ↦ (hSR rrow).trans_eq (congrFun hRHS rrow)⟩

/-- Optimistic single-depot, single-charger-type aggregate relaxation of `inst` used for
strengthened multi-route feasibility cuts (19) (`main_revision_arxiv.tex:591-595`). -/
@[reducible, expose] def aggregateDepotInst :
    BFEPInstance R B Unit J Unit where
  numPeriods := inst.numPeriods
  numIntervals := inst.numIntervals
  numIntervals_pos := inst.numIntervals_pos
  batteryCap := inst.batteryCap
  batteryCap_pos := inst.batteryCap_pos
  terminalsOf := inst.terminalsOf
  fastSharing := inst.fastSharing
  fastSharing_pos := inst.fastSharing_pos
  chargeTime r b _ _ s :=
    if h : (Finset.univ : Finset (I × K)).Nonempty then
      Finset.univ.inf' h fun q : I × K ↦ inst.chargeTime r b q.1 q.2 s
    else 1
  chargeTime_pos r b _ _ s := by
    by_cases h : (Finset.univ : Finset (I × K)).Nonempty
    · simp only [h, ↓reduceDIte]
      rw [Finset.lt_inf'_iff]; intro q _; exact inst.chargeTime_pos r b q.1 q.2 s
    · simp only [h, ↓reduceDIte]; exact Nat.one_pos
  demand := inst.demand
  discountFactor := inst.discountFactor
  discountFactor_pos := inst.discountFactor_pos
  discountFactor_le_one := inst.discountFactor_le_one
  initialState :=
    { depotCharger := fun _ _ ↦ ∑ i : I, ∑ k : K, inst.initialState.depotCharger i k
      termCharger := inst.initialState.termCharger
      depotBeb := inst.initialState.depotBeb
      onRouteBeb := inst.initialState.onRouteBeb
      convBus := inst.initialState.convBus }
  investBudget := inst.investBudget
  bebTarget := inst.bebTarget
  retireCap := inst.retireCap
  depotCap _ := ∑ i : I, inst.depotCap i
  terminalCap := inst.terminalCap
  investCost _ := 0
  maintCost _ := 0
  maintCost_mono _ _ _ _ := le_rfl
  serviceCost := inst.serviceCost
  serviceCost_nonneg := inst.serviceCost_nonneg
  idleCost := inst.idleCost
  idleCost_nonneg := inst.idleCost_nonneg
  chargeCost p r b _ _ s t :=
    if h : (Finset.univ : Finset (I × K)).Nonempty then
      Finset.univ.inf' h fun q : I × K ↦ inst.chargeCost p r b q.1 q.2 s t
    else 0
  chargeCost_nonneg p r b _ _ s t := by
    by_cases h : (Finset.univ : Finset (I × K)).Nonempty
    · simp only [h, ↓reduceDIte]
      rw [Finset.le_inf'_iff]; intro q _; exact inst.chargeCost_nonneg p r b q.1 q.2 s t
    · simp only [h, ↓reduceDIte]; exact le_rfl
  onRouteCost := inst.onRouteCost
  onRouteCost_nonneg := inst.onRouteCost_nonneg
  convCost := inst.convCost
  convCost_nonneg := inst.convCost_nonneg

lemma aggregateDepotInst_chargeTime_le (r : R) (b : B)
    (i : I) (k : K) (s : Fin (inst.batteryCap b)) :
    (inst.aggregateDepotInst).chargeTime r b () () s ≤ inst.chargeTime r b i k s := by
  have h : (Finset.univ : Finset (I × K)).Nonempty := ⟨(i, k), Finset.mem_univ _⟩
  simp only [h, ↓reduceDIte]
  exact Finset.inf'_le (f := fun q : I × K ↦ inst.chargeTime r b q.1 q.2 s)
    (Finset.mem_univ (i, k))

/-- Aggregate-depot strategic state placing `c` total depot chargers at `((), ())`. -/
def aggregateDepotState (xp : StrategicState R B I J K) (c : ℕ) :
    StrategicState R B Unit J Unit where
  depotCharger _ _ := c
  termCharger := xp.termCharger
  depotBeb := xp.depotBeb
  onRouteBeb := xp.onRouteBeb
  convBus := xp.convBus

/-- Feasibility of `c` total aggregate depot chargers for `(η_p, tildeChi_p)` in period `p`. -/
def IsAggregateDepotFeasible (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) (c : ℕ) : Prop :=
  ∃ y, (inst.aggregateDepotInst).IsOperationalFeasible p (aggregateDepotState xp c) y

/-- Minimum aggregate depot chargers `\bar{\chi}'^{LB}_p ∈ ℕ ∪ {∞}` required in `(19)`
(`main_revision_arxiv.tex:591`). -/
noncomputable def aggregateDepotMinChargers (p : Fin inst.numPeriods)
    (xp' : StrategicState R B I J K) : WithTop ℕ := by
  classical
  exact if h : ∃ c : ℕ, inst.IsAggregateDepotFeasible p xp' c then ↑(Nat.find h) else ⊤

lemma not_isAggregateDepotFeasible_of_lt_aggregateDepotMinChargers
    {p : Fin inst.numPeriods} {xp' : StrategicState R B I J K} {c : ℕ}
    (hlt : (c : WithTop ℕ) < inst.aggregateDepotMinChargers p xp') :
    ¬ inst.IsAggregateDepotFeasible p xp' c := by
  classical
  rw [aggregateDepotMinChargers] at hlt
  split_ifs at hlt with h
  · exact Nat.find_min h (WithTop.coe_lt_coe.mp hlt)
  · exact fun hc ↦ h ⟨c, hc⟩

private lemma routesOf_aggregateDepotInst (j : J) :
    (inst.aggregateDepotInst).routesOf j = inst.routesOf j := by
  rw [routesOf_def, routesOf_def]

private def aggregateDepotVars
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    OperationalVars R B Unit J Unit inst.batteryCap inst.numIntervals ℕ where
  w := y.w
  v r b s t :=
    if hs : s.1 < inst.batteryCap b then
      y.v r b s t + ∑ i : I, ∑ k : K,
        ∑ l ∈ Finset.range (inst.chargeTime r b i k ⟨s.1, hs⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨s.1, hs⟩),
          y.z r b i k ⟨s.1, hs⟩ (t - ((l : ℕ) : ZMod inst.numIntervals))
    else y.v r b s t
  z r b _ _ s t :=
    ∑ i : I, ∑ k : K, y.z r b i k s
      (t - (((inst.chargeTime r b i k s -
        (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) : ZMod inst.numIntervals)))
  wTilde := y.wTilde
  wHat := y.wHat

private lemma isOperationalConstraints_aggregateDepotInst
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K} {c : ℕ}
    {y : OperationalVars R B Unit J Unit inst.batteryCap inst.numIntervals ℝ}
    (h1 : ∀ t : ZMod inst.numIntervals,
      ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
          y.z r b () () s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤ (c : ℝ))
    (h2 : ∀ j : J, ∀ t : ZMod inst.numIntervals,
      ∑ r ∈ inst.routesOf j, y.wTilde r j t ≤ inst.fastSharing * (xp.termCharger j : ℝ))
    (h3 : ∀ r : R, ∀ t : ZMod inst.numIntervals,
      (inst.demand p r t : ℝ) ≤ (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
        (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t)
    (h4 : ∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals,
      let sb := inst.batteryCap b
      let hpos := inst.batteryCap_pos b
      y.w r b ⟨sb - 1, Nat.sub_lt hpos Nat.one_pos⟩ t + y.v r b ⟨sb, Nat.lt_succ_self sb⟩ t =
        (∑ s' : Fin sb,
          y.z r b () () s'
            (t - (((inst.aggregateDepotInst).chargeTime r b () () s' : ℕ) :
              ZMod inst.numIntervals))) +
        y.v r b ⟨sb, Nat.lt_succ_self sb⟩ (t - 1))
    (h5 : ∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals, ∀ s : ℕ, (hs1 : 1 ≤ s) →
      (hs2 : s < inst.batteryCap b) →
      y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t + y.z r b () () ⟨s, hs2⟩ t =
        y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1))
    (h6 : ∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals,
      let hpos := inst.batteryCap_pos b
      y.z r b () () ⟨0, hpos⟩ t + y.v r b ⟨0, Nat.succ_pos _⟩ t =
        y.w r b ⟨0, hpos⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1))
    (h7 : ∀ r : R, ∀ b : B,
      (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
      (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
      (∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
          y.z r b () () s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (xp.depotBeb r b : ℝ))
    (h8 : ∀ r : R, ∀ t : ZMod inst.numIntervals,
      ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ (xp.onRouteBeb r : ℝ))
    (h9 : ∀ r : R, ∀ t : ZMod inst.numIntervals, y.wHat r t ≤ (xp.convBus r : ℝ))
    (h10 : ∀ r : R, ∀ j : J, j ∉ inst.terminalsOf r → ∀ t : ZMod inst.numIntervals,
      y.wTilde r j t = 0) :
    (inst.aggregateDepotInst).IsOperationalConstraints p (aggregateDepotState xp c) y := by
  refine (isOperationalConstraints_def (inst := inst.aggregateDepotInst) p
    (aggregateDepotState xp c) y).mpr ?_
  refine ⟨fun _ _ t ↦ ?_, fun j t ↦ ?_, fun r t ↦ h3 r t, fun r b t ↦ ?_,
    fun r b t s hs1 hs2 ↦ ?_, fun r b t ↦ ?_, fun r b ↦ ?_,
    fun r t ↦ h8 r t, fun r t ↦ h9 r t, fun r j hj t ↦ h10 r j hj t⟩
  · exact h1 t
  · have h2' := h2 j t; rw [← inst.routesOf_aggregateDepotInst j] at h2'; exact h2'
  · simp only [Finset.univ_unique, Finset.sum_singleton]; exact h4 r b t
  · simp only [Finset.univ_unique, Finset.sum_singleton]; exact h5 r b t s hs1 hs2
  · simp only [Finset.univ_unique, Finset.sum_singleton]; exact h6 r b t
  · simp only [Finset.univ_unique, Finset.sum_singleton]; exact h7 r b

private lemma isOperationalFeasible_aggregateDepotInst
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K} {c : ℕ}
    {y : OperationalVars R B Unit J Unit inst.batteryCap inst.numIntervals ℕ}
    (h : (inst.aggregateDepotInst).IsOperationalConstraints p (aggregateDepotState xp c)
      y.toReal) :
    (inst.aggregateDepotInst).IsOperationalFeasible p (aggregateDepotState xp c) y :=
  (isOperationalFeasible_iff (inst := inst.aggregateDepotInst)).mpr h

lemma isAggregateDepotFeasible_of_isOperationalFeasible
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) :
    inst.IsAggregateDepotFeasible p xp (∑ i : I, ∑ k : K, xp.depotCharger i k) := by
  let yAgg : OperationalVars R B Unit J Unit inst.batteryCap inst.numIntervals ℕ :=
    inst.aggregateDepotVars y
  have hc := (isOperationalConstraints_def inst p xp y.toReal) ▸
    ((inst.isOperationalFeasible_iff).mp hy)
  have hw_eq : ∀ r b (s : Fin (inst.batteryCap b)) (t : ZMod inst.numIntervals),
      yAgg.toReal.w r b s t = y.toReal.w r b s t := fun r b s t ↦ by
    rw [OperationalVars.toReal_w, OperationalVars.toReal_w]; rfl
  have hwt_eq : ∀ r j (t : ZMod inst.numIntervals),
      yAgg.toReal.wTilde r j t = y.toReal.wTilde r j t := fun r j t ↦ by
    rw [OperationalVars.toReal_wTilde, OperationalVars.toReal_wTilde]; rfl
  have hwh_eq : ∀ r (t : ZMod inst.numIntervals),
      yAgg.toReal.wHat r t = y.toReal.wHat r t := fun r t ↦ by
    rw [OperationalVars.toReal_wHat, OperationalVars.toReal_wHat]; rfl
  have hz_eq : ∀ r b (s : Fin (inst.batteryCap b)) (t : ZMod inst.numIntervals),
      yAgg.toReal.z r b () () s t =
        ∑ i : I, ∑ k : K, y.toReal.z r b i k s
          (t - (((inst.chargeTime r b i k s -
            (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) :
            ZMod inst.numIntervals))) := fun r b s t ↦ by
    simp only [OperationalVars.toReal_z, yAgg, aggregateDepotVars, Nat.cast_sum]
  have hv_lt : ∀ r b (s : ℕ) (hs : s < inst.batteryCap b) (t : ZMod inst.numIntervals),
      yAgg.toReal.v r b ⟨s, Nat.lt_succ_of_lt hs⟩ t =
        y.toReal.v r b ⟨s, Nat.lt_succ_of_lt hs⟩ t + ∑ i : I, ∑ k : K,
          ∑ l ∈ Finset.range (inst.chargeTime r b i k ⟨s, hs⟩ -
              (inst.aggregateDepotInst).chargeTime r b () () ⟨s, hs⟩),
            y.toReal.z r b i k ⟨s, hs⟩ (t - ((l : ℕ) : ZMod inst.numIntervals)) :=
    fun r b s hs t ↦ by
      simp only [OperationalVars.toReal_v, OperationalVars.toReal_z, yAgg, aggregateDepotVars, hs,
        ↓reduceDIte, Nat.cast_add, Nat.cast_sum]
  refine ⟨yAgg, inst.isOperationalFeasible_aggregateDepotInst
    (inst.isOperationalConstraints_aggregateDepotInst
      (fun t ↦ ?_) (fun j t ↦ ?_) (fun r t ↦ ?_) (fun r b t ↦ ?_)
      (fun r b t s hs1 hs2 ↦ ?_) (fun r b t ↦ ?_) (fun r b ↦ ?_)
      (fun r t ↦ ?_) (fun r t ↦ ?_) (fun r j hj t ↦ ?_))⟩
  · have hstep1 :
        (∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
            yAgg.toReal.z r b () () s (t - ((l : ℕ) : ZMod inst.numIntervals))) ≤
          ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
            ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
              y.toReal.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) := by
      refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun r _ ↦
        Finset.sum_le_sum fun s _ ↦ ?_
      simp_rw [hz_eq, Finset.sum_comm (f := fun l i ↦ ∑ k : K, y.toReal.z r b i k s
        ((t - ((l : ℕ) : ZMod inst.numIntervals)) -
          (((inst.chargeTime r b i k s -
            (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) : ZMod inst.numIntervals))))]
      have hswap : (∑ i : I, ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
          ∑ k : K, y.toReal.z r b i k s
            ((t - ((l : ℕ) : ZMod inst.numIntervals)) -
              (((inst.chargeTime r b i k s -
                (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) :
                ZMod inst.numIntervals)))) =
          ∑ i : I, ∑ k : K, ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
            y.toReal.z r b i k s
              ((t - ((l : ℕ) : ZMod inst.numIntervals)) -
                (((inst.chargeTime r b i k s -
                  (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) :
                  ZMod inst.numIntervals))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
        zmod_sum_range_shift_le (fun u ↦ by rw [OperationalVars.toReal_z]; exact Nat.cast_nonneg _)
          t (inst.aggregateDepotInst_chargeTime_le r b i k s)
    have hstep2 :
        (∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.toReal.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
          ∑ i : I, ∑ k : K, ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
            ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
              y.toReal.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) :=
      sum_ik_swap_brs inst.batteryCap fun i k b r s ↦
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.toReal.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))
    have hstep3 :
        (∑ i : I, ∑ k : K, ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.toReal.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) ≤
          ((∑ i : I, ∑ k : K, xp.depotCharger i k : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun k _ ↦ hc.1 i k t
    exact hstep1.trans (hstep2.le.trans hstep3)
  · simp_rw [hwt_eq]; exact hc.2.1 j t
  · simp_rw [hw_eq, hwt_eq, hwh_eq]; exact hc.2.2.1 r t
  · dsimp only
    have hsb : ¬ inst.batteryCap b < inst.batteryCap b := lt_irrefl _
    have hve : ∀ u, yAgg.toReal.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ u =
        y.toReal.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ u := fun u ↦ by
      rw [OperationalVars.toReal_v, OperationalVars.toReal_v]
      simp only [yAgg, aggregateDepotVars, hsb, ↓reduceDIte]
    rw [hw_eq, hve t, hve (t - 1)]
    have hzr :
        (∑ s' : Fin (inst.batteryCap b), yAgg.toReal.z r b () () s'
          (t - (((inst.aggregateDepotInst).chargeTime r b () () s' : ℕ) :
            ZMod inst.numIntervals))) =
          ∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b), y.toReal.z r b i k s'
            (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals)) := by
      simp_rw [hz_eq]
      have hcomm :
          (∑ s' : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, y.toReal.z r b i k s'
            ((t - (((inst.aggregateDepotInst).chargeTime r b () () s' : ℕ) :
                ZMod inst.numIntervals)) -
              (((inst.chargeTime r b i k s' -
                (inst.aggregateDepotInst).chargeTime r b () () s' : ℕ) :
                ZMod inst.numIntervals)))) =
            ∑ i : I, ∑ k : K, ∑ s' : Fin (inst.batteryCap b), y.toReal.z r b i k s'
              ((t - (((inst.aggregateDepotInst).chargeTime r b () () s' : ℕ) :
                  ZMod inst.numIntervals)) -
                (((inst.chargeTime r b i k s' -
                  (inst.aggregateDepotInst).chargeTime r b () () s' : ℕ) :
                  ZMod inst.numIntervals))) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun s' _ ↦ ?_
      have hadd := Nat.add_sub_cancel' (inst.aggregateDepotInst_chargeTime_le r b i k s')
      congr 1; rw [sub_sub, ← Nat.cast_add, hadd]
    rw [hzr]; exact hc.2.2.2.1 r b t
  · rw [hw_eq, hw_eq, hv_lt r b s hs2 t, hv_lt r b s hs2 (t - 1), hz_eq r b ⟨s, hs2⟩ t]
    have htele :
        (∑ i : I, ∑ k : K, ∑ l ∈ Finset.range (inst.chargeTime r b i k ⟨s, hs2⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨s, hs2⟩),
          y.toReal.z r b i k ⟨s, hs2⟩ (t - ((l : ℕ) : ZMod inst.numIntervals))) -
        (∑ i : I, ∑ k : K, ∑ l ∈ Finset.range (inst.chargeTime r b i k ⟨s, hs2⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨s, hs2⟩),
          y.toReal.z r b i k ⟨s, hs2⟩ ((t - 1) - ((l : ℕ) : ZMod inst.numIntervals))) +
        (∑ i : I, ∑ k : K, y.toReal.z r b i k ⟨s, hs2⟩
          (t - (((inst.chargeTime r b i k ⟨s, hs2⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨s, hs2⟩ : ℕ) :
            ZMod inst.numIntervals)))) =
          ∑ i : I, ∑ k : K, y.toReal.z r b i k ⟨s, hs2⟩ t := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦
        zmod_sum_range_sub_step (fun u ↦ y.toReal.z r b i k ⟨s, hs2⟩ u) _ t
    have hcMid := hc.2.2.2.2.1 r b t s hs1 hs2
    linarith
  · dsimp only
    have hpos := inst.batteryCap_pos b
    rw [hv_lt r b 0 hpos t, hv_lt r b 0 hpos (t - 1), hz_eq, hw_eq]
    have htele :
        (∑ i : I, ∑ k : K, ∑ l ∈ Finset.range (inst.chargeTime r b i k ⟨0, hpos⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨0, hpos⟩),
          y.toReal.z r b i k ⟨0, hpos⟩ (t - ((l : ℕ) : ZMod inst.numIntervals))) -
        (∑ i : I, ∑ k : K, ∑ l ∈ Finset.range (inst.chargeTime r b i k ⟨0, hpos⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨0, hpos⟩),
          y.toReal.z r b i k ⟨0, hpos⟩ ((t - 1) - ((l : ℕ) : ZMod inst.numIntervals))) +
        (∑ i : I, ∑ k : K, y.toReal.z r b i k ⟨0, hpos⟩
          (t - (((inst.chargeTime r b i k ⟨0, hpos⟩ -
            (inst.aggregateDepotInst).chargeTime r b () () ⟨0, hpos⟩ : ℕ) :
            ZMod inst.numIntervals)))) =
          ∑ i : I, ∑ k : K, y.toReal.z r b i k ⟨0, hpos⟩ t := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦
        zmod_sum_range_sub_step (fun u ↦ y.toReal.z r b i k ⟨0, hpos⟩ u) _ t
    have hcEmpty := hc.2.2.2.2.2.1 r b t
    linarith
  · have hwsplit : (∑ s : Fin (inst.batteryCap b), yAgg.toReal.w r b s 0) =
        ∑ s : Fin (inst.batteryCap b), y.toReal.w r b s 0 :=
      Finset.sum_congr rfl fun s _ ↦ hw_eq r b s 0
    have hvsplit :
        (∑ s : Fin (inst.batteryCap b + 1), yAgg.toReal.v r b s 0) =
          (∑ s : Fin (inst.batteryCap b + 1), y.toReal.v r b s 0) +
            ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
              ∑ l ∈ Finset.range (inst.chargeTime r b i k s -
                  (inst.aggregateDepotInst).chargeTime r b () () s),
                y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlast : yAgg.toReal.v r b (Fin.last (inst.batteryCap b)) 0 =
          y.toReal.v r b (Fin.last (inst.batteryCap b)) 0 := by
        have hs : ¬ (Fin.last (inst.batteryCap b)).1 < inst.batteryCap b := by simp [Fin.last]
        rw [OperationalVars.toReal_v, OperationalVars.toReal_v]
        simp only [yAgg, aggregateDepotVars, hs, ↓reduceDIte]
      have hcast :
          ∑ s : Fin (inst.batteryCap b), yAgg.toReal.v r b s.castSucc 0 =
            (∑ s : Fin (inst.batteryCap b), y.toReal.v r b s.castSucc 0) +
              ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
                ∑ l ∈ Finset.range (inst.chargeTime r b i k s -
                    (inst.aggregateDepotInst).chargeTime r b () () s),
                  y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs := hv_lt r b s.1 s.2 0
        simp_rw [zero_sub] at hs
        exact hs
      rw [hcast, hlast]; ring
    have hzsplit :
        (∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
            yAgg.toReal.z r b () () s (-((l : ℕ) : ZMod inst.numIntervals))) =
          ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
            ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
              y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals) -
                (((inst.chargeTime r b i k s -
                  (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) :
                  ZMod inst.numIntervals))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [hz_eq r b s, Finset.sum_comm (f := fun l i ↦ ∑ k : K, y.toReal.z r b i k s
        (-((l : ℕ) : ZMod inst.numIntervals) -
          (((inst.chargeTime r b i k s -
            (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) : ZMod inst.numIntervals))))]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hcomb :
        (∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s -
              (inst.aggregateDepotInst).chargeTime r b () () s),
            y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) +
        (∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
          ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
            y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals) -
              (((inst.chargeTime r b i k s -
                (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) :
                ZMod inst.numIntervals)))) =
          ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
            ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
              y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals)) := by
      rw [← Finset.sum_add_distrib]
      have hinner :
          (∑ s : Fin (inst.batteryCap b),
            ((∑ i : I, ∑ k : K,
                ∑ l ∈ Finset.range (inst.chargeTime r b i k s -
                    (inst.aggregateDepotInst).chargeTime r b () () s),
                  y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) +
              (∑ i : I, ∑ k : K,
                ∑ l ∈ Finset.range ((inst.aggregateDepotInst).chargeTime r b () () s),
                  y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals) -
                    (((inst.chargeTime r b i k s -
                      (inst.aggregateDepotInst).chargeTime r b () () s : ℕ) :
                      ZMod inst.numIntervals)))))) =
            ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K,
              ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
                y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦
          zmod_sum_range_split (fun u ↦ y.toReal.z r b i k s u)
            (inst.aggregateDepotInst_chargeTime_le r b i k s)
      rw [hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hwsplit, hvsplit, hzsplit]
    have hcInit := hc.2.2.2.2.2.2.1 r b
    linarith
  · simp_rw [hwt_eq]; exact hc.2.2.2.2.2.2.2.1 r t
  · rw [hwh_eq]; exact hc.2.2.2.2.2.2.2.2.1 r t
  · rw [hwt_eq]; exact hc.2.2.2.2.2.2.2.2.2 r j hj t

/-- Soundness of the strengthened multi-route aggregate-depot feasibility cut (19) (`feasCutMR`)
whenever `0 < chiLB` and `chiLB ≤ aggregateDepotMinChargers p xp'`. -/
theorem feasCutMR_sound {p : Fin inst.numPeriods}
    {xp' xp : StrategicState R B I J K} {chiLB : ℕ}
    (hpos : 0 < chiLB)
    (hLB : (chiLB : WithTop ℕ) ≤ inst.aggregateDepotMinChargers p xp')
    (hfeas : ∃ y, inst.IsOperationalFeasible p xp y) :
    feasCutMR xp' chiLB xp := by
  intro ⟨hdep, honr, hconv, hterm, hsum⟩
  obtain ⟨y, hy⟩ := hfeas
  have hagg := inst.isAggregateDepotFeasible_of_isOperationalFeasible hy
  have hle_state : aggregateDepotState xp (∑ i : I, ∑ k : K, xp.depotCharger i k) ≤
      aggregateDepotState xp' (chiLB - 1) := by
    rw [strategicState_le_iff]
    exact ⟨fun _ _ ↦ hsum, hterm, hdep, honr, hconv⟩
  obtain ⟨yAgg, hyAgg⟩ := hagg
  have hfeas' : inst.IsAggregateDepotFeasible p xp' (chiLB - 1) :=
    ⟨yAgg, (inst.aggregateDepotInst).isOperationalFeasible_mono_state hle_state hyAgg⟩
  have hlt : ((chiLB - 1 : ℕ) : WithTop ℕ) < inst.aggregateDepotMinChargers p xp' :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.sub_lt hpos zero_lt_one)) hLB
  exact inst.not_isAggregateDepotFeasible_of_lt_aggregateDepotMinChargers hlt hfeas'

/-- Variant of `feasCutMR_sound` directly driven by the Algorithm 1 trigger
`∑ i, ∑ k, xp'.depotCharger i k < chiLB`. -/
theorem feasCutMR_sound_of_sum_lt {p : Fin inst.numPeriods}
    {xp' xp : StrategicState R B I J K} {chiLB : ℕ}
    (hlt_sum : ∑ i : I, ∑ k : K, xp'.depotCharger i k < chiLB)
    (hLB : (chiLB : WithTop ℕ) ≤ inst.aggregateDepotMinChargers p xp')
    (hfeas : ∃ y, inst.IsOperationalFeasible p xp y) :
    feasCutMR xp' chiLB xp :=
  inst.feasCutMR_sound (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_sum) hLB hfeas

/-- Soundness of the generic monotone feasibility cut (20) (`feasCutGen`). -/
theorem feasCutGen_sound {p : Fin inst.numPeriods} {xp' xp : StrategicState R B I J K}
    (hinfeas : xp' ∉ inst.periodSupport p)
    (hfeas : ∃ y, inst.IsOperationalFeasible p xp y) :
    feasCutGen xp' xp := by
  intro hle
  apply hinfeas
  rw [mem_periodSupport_iff_exists_feasible]
  obtain ⟨y, hy⟩ := hfeas
  exact ⟨y, inst.isOperationalFeasible_mono_state hle hy⟩

end MonotoneFeasSoundness

end BFEPInstance

/-- Counterexample showing that the single-route monotone feasibility cut (18)
(Eq. `(18)`, `main_revision_arxiv.tex:585-589`) requires `(inst.terminalsOf r).Nonempty`
(`main_revision_arxiv.tex:296` permits depot-only routes with `\mathcal{J}(r) = ∅`): when
`inst.terminalsOf r = ∅`, on-route BEBs cannot serve demand in `(2d)`, so `xp'` with one on-route
BEB and zero conventional buses is fleet-assignment infeasible, yet `xp` with zero on-route BEBs and
one conventional bus is operationally feasible (and both plans are strategically feasible) while
violating `feasCutSR () xp' xp`. -/
theorem feasCutSR_empty_terminals_counterexample :
    ∃ (inst : BFEPInstance Unit Unit Unit Unit Unit)
      (p : Fin inst.numPeriods)
      (xp' xp : StrategicState Unit Unit Unit Unit Unit)
      (y : OperationalVars Unit Unit Unit Unit Unit inst.batteryCap inst.numIntervals ℕ),
      inst.terminalsOf () = ∅ ∧
      inst.IsStrategicFeasible (fun _ ↦ xp') ∧
      inst.IsStrategicFeasible (fun _ ↦ xp) ∧
      (¬ ∃ y', inst.IsFleetAssignmentFeasible p () xp' y') ∧
      inst.IsOperationalFeasible p xp y ∧
      ¬ feasCutSR () xp' xp := by
  let xp' : StrategicState Unit Unit Unit Unit Unit :=
    { depotCharger := fun _ _ ↦ 0, termCharger := fun _ ↦ 0, depotBeb := fun _ _ ↦ 0,
      onRouteBeb := fun _ ↦ 1, convBus := fun _ ↦ 0 }
  let xp : StrategicState Unit Unit Unit Unit Unit :=
    { depotCharger := fun _ _ ↦ 0, termCharger := fun _ ↦ 0, depotBeb := fun _ _ ↦ 0,
      onRouteBeb := fun _ ↦ 0, convBus := fun _ ↦ 1 }
  let inst : BFEPInstance Unit Unit Unit Unit Unit :=
    { numPeriods := 1, numIntervals := 1, numIntervals_pos := Nat.one_pos
      batteryCap := fun _ ↦ 1, batteryCap_pos := fun _ ↦ Nat.one_pos
      terminalsOf := fun _ ↦ ∅
      fastSharing := 1, fastSharing_pos := zero_lt_one
      chargeTime := fun _ _ _ _ _ ↦ 1, chargeTime_pos := fun _ _ _ _ _ ↦ Nat.one_pos
      demand := fun _ _ _ ↦ 1
      discountFactor := 1, discountFactor_pos := zero_lt_one, discountFactor_le_one := le_rfl
      initialState := xp
      investBudget := fun _ ↦ 0, bebTarget := fun _ ↦ 0, retireCap := fun _ ↦ 1
      depotCap := fun _ ↦ 0, terminalCap := fun _ ↦ 0
      investCost := fun _ ↦ 0, maintCost := fun _ ↦ 0
      maintCost_mono := fun _ _ _ _ ↦ le_rfl
      serviceCost := fun _ _ _ _ _ ↦ 0, serviceCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
      idleCost := fun _ _ _ _ _ ↦ 0, idleCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
      chargeCost := fun _ _ _ _ _ _ _ ↦ 0, chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ le_rfl
      onRouteCost := fun _ _ _ _ ↦ 0, onRouteCost_nonneg := fun _ _ _ _ ↦ le_rfl
      convCost := fun _ _ _ ↦ 0, convCost_nonneg := fun _ _ _ ↦ le_rfl }
  let y : OperationalVars Unit Unit Unit Unit Unit inst.batteryCap inst.numIntervals ℕ :=
    { w := fun _ _ _ _ ↦ 0, v := fun _ _ _ _ ↦ 0, z := fun _ _ _ _ _ _ ↦ 0
      wTilde := fun _ _ _ ↦ 0, wHat := fun _ ↦ 1 }
  have hSxp' : inst.IsStrategicFeasible (fun _ ↦ xp') := by
    rw [BFEPInstance.isStrategicFeasible_iff]
    intro p; have : p = 0 := Subsingleton.elim p 0; subst this
    simp [BFEPInstance.prevState_def, inst, xp, xp']
  have hSxp : inst.IsStrategicFeasible (fun _ ↦ xp) := by
    rw [BFEPInstance.isStrategicFeasible_iff]
    intro p; have : p = 0 := Subsingleton.elim p 0; subst this
    simp [BFEPInstance.prevState_def, inst, xp]
  have hinfeas : ¬ ∃ y', inst.IsFleetAssignmentFeasible (0 : Fin 1) () xp' y' := by
    rintro ⟨y', hy'⟩
    rw [BFEPInstance.isFleetAssignmentFeasible_iff] at hy'
    have hnn : ∀ col, 0 ≤ y'.toReal.routeVec inst () col := fun col ↦ by
      cases col with
      | w b s t =>
        rw [OperationalVars.routeVec_w, OperationalVars.toReal_w]; exact Nat.cast_nonneg _
      | v b s t =>
        rw [OperationalVars.routeVec_v, OperationalVars.toReal_v]; exact Nat.cast_nonneg _
      | z b i k s t =>
        rw [OperationalVars.routeVec_z, OperationalVars.toReal_z]; exact Nat.cast_nonneg _
      | wTilde j t =>
        rw [OperationalVars.routeVec_wTilde, OperationalVars.toReal_wTilde]; exact Nat.cast_nonneg _
      | wHat t =>
        rw [OperationalVars.routeVec_wHat, OperationalVars.toReal_wHat]; exact Nat.cast_nonneg _
    have hdep_term_nn : ∀ col,
        0 ≤ inst.routeMat () (.depotFleet ()) col * y'.toReal.routeVec inst () col := fun col ↦ by
      refine mul_nonneg ?_ (hnn col)
      cases col with
      | w b' s' t' =>
        simp only [BFEPInstance.routeMat_def]; split_ifs <;> norm_num
      | v b' s' t' =>
        simp only [BFEPInstance.routeMat_def]; split_ifs <;> norm_num
      | z b' i k s t' =>
        simp only [BFEPInstance.routeMat_def]; split_ifs <;> positivity
      | wTilde _ _ => simp only [BFEPInstance.routeMat_def]; exact le_rfl
      | wHat _ => simp only [BFEPInstance.routeMat_def]; exact le_rfl
    have hdep_le := hy' (.depotFleet ())
    rw [Matrix.mulVec, dotProduct] at hdep_le
    have hw_le : y'.toReal.routeVec inst () (.w () ⟨0, Nat.one_pos⟩ 0) ≤
        ∑ col, inst.routeMat () (.depotFleet ()) col * y'.toReal.routeVec inst () col := by
      have hterm : y'.toReal.routeVec inst () (.w () ⟨0, Nat.one_pos⟩ 0) =
          inst.routeMat () (.depotFleet ()) (.w () ⟨0, Nat.one_pos⟩ 0) *
            y'.toReal.routeVec inst () (.w () ⟨0, Nat.one_pos⟩ 0) := by
        rw [BFEPInstance.routeMat_def]; simp
      rw [hterm]
      exact Finset.single_le_sum (fun col _ ↦ hdep_term_nn col) (Finset.mem_univ _)
    have hw_zero : y'.w () () ⟨0, Nat.one_pos⟩ 0 = 0 := by
      have h1 : (y'.w () () ⟨0, Nat.one_pos⟩ 0 : ℝ) ≤ (xp'.depotBeb () () : ℝ) := by
        have hx := hw_le.trans hdep_le
        rw [OperationalVars.routeVec_w, OperationalVars.toReal_w] at hx
        simpa [BFEPInstance.routeRHS_def] using hx
      have h2 : (y'.w () () ⟨0, Nat.one_pos⟩ 0 : ℝ) ≤ 0 := by simpa [xp'] using h1
      exact Nat.cast_eq_zero.mp (le_antisymm h2 (Nat.cast_nonneg _))
    have hconv_term_nn : ∀ col,
        0 ≤ inst.routeMat () (.convFleet 0) col * y'.toReal.routeVec inst () col := fun col ↦ by
      refine mul_nonneg ?_ (hnn col)
      cases col with
      | wHat t' => simp only [BFEPInstance.routeMat_def]; split_ifs <;> norm_num
      | _ => simp only [BFEPInstance.routeMat_def]; exact le_rfl
    have hconv_le := hy' (.convFleet 0)
    rw [Matrix.mulVec, dotProduct] at hconv_le
    have hwh_le : y'.toReal.routeVec inst () (.wHat 0) ≤
        ∑ col, inst.routeMat () (.convFleet 0) col * y'.toReal.routeVec inst () col := by
      have hterm : y'.toReal.routeVec inst () (.wHat 0) =
          inst.routeMat () (.convFleet 0) (.wHat 0) * y'.toReal.routeVec inst () (.wHat 0) := by
        rw [BFEPInstance.routeMat_def]; simp
      rw [hterm]
      exact Finset.single_le_sum (fun col _ ↦ hconv_term_nn col) (Finset.mem_univ _)
    have hwh_zero : y'.wHat () 0 = 0 := by
      have h1 : (y'.wHat () 0 : ℝ) ≤ (xp'.convBus () : ℝ) := by
        have hx := hwh_le.trans hconv_le
        rw [OperationalVars.routeVec_wHat, OperationalVars.toReal_wHat] at hx
        simpa [BFEPInstance.routeRHS_def] using hx
      have h2 : (y'.wHat () 0 : ℝ) ≤ 0 := by simpa [xp'] using h1
      exact Nat.cast_eq_zero.mp (le_antisymm h2 (Nat.cast_nonneg _))
    have hdem_le := hy' (.demand 0)
    rw [Matrix.mulVec, dotProduct] at hdem_le
    have hdem_zero :
        (∑ col, inst.routeMat () (.demand 0) col * y'.toReal.routeVec inst () col) = 0 := by
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      cases col with
      | w b' s' t' =>
        have hb : b' = () := Subsingleton.elim b' ()
        have hs : s' = ⟨0, Nat.one_pos⟩ := Fin.eq_zero s'
        have ht : t' = 0 := Subsingleton.elim t' 0
        subst hb hs ht
        rw [OperationalVars.routeVec_w, OperationalVars.toReal_w, hw_zero, Nat.cast_zero, mul_zero]
      | v _ _ _ => rw [BFEPInstance.routeMat_def]; simp
      | z _ _ _ _ _ => rw [BFEPInstance.routeMat_def]; simp
      | wTilde j t' =>
        rw [BFEPInstance.routeMat_def]; simp [inst]
      | wHat t' =>
        have ht : t' = 0 := Subsingleton.elim t' 0
        subst ht
        rw [OperationalVars.routeVec_wHat, OperationalVars.toReal_wHat, hwh_zero,
          Nat.cast_zero, mul_zero]
    rw [hdem_zero, BFEPInstance.routeRHS_def] at hdem_le
    simp only [inst] at hdem_le
    norm_num at hdem_le
  have hOp : inst.IsOperationalFeasible (0 : Fin 1) xp y := by
    rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
    refine ⟨fun _ _ _ ↦ by simp [inst, y], fun _ _ ↦ by simp [inst, y], fun _ t ↦ ?_,
      fun _ _ _ ↦ by simp [inst, y], fun _ _ _ s hs1 hs2 ↦ ?_, fun _ _ _ ↦ by simp [inst, y],
      fun _ _ ↦ by simp [inst, xp, y], fun _ _ ↦ by simp [inst, xp, y],
      fun _ _ ↦ by simp [inst, xp, y], fun _ _ _ _ ↦ by simp [inst, y]⟩
    · simp [inst, xp, y]
    · simp only [inst] at hs2; omega
  refine ⟨inst, (0 : Fin 1), xp', xp, y, rfl, hSxp', hSxp, hinfeas, hOp, ?_⟩
  simp [feasCutSR_iff, xp, xp']

/-! ### Sparse Indicator Pool Encoding (`main_revision_arxiv.tex:1088-1090`) -/

section SparseIndicatorPool

/-- Binary indicator `a l k ∈ {0, 1}` satisfying `(k + 1) * a l k ≤ v l` implies
`a l k ≤ 1[k + 1 ≤ v l]` (Appendix Sec. 4, `main_revision_arxiv.tex:1088`). -/
theorem sparseIndicator_le_ind {v_l a : ℝ} {k : ℕ}
    (hbin : a = 0 ∨ a = 1) (hlb : ((k : ℝ) + 1) * a ≤ v_l) (hvNat : ∃ n : ℕ, v_l = n) :
    a ≤ ind (k + 1 ≤ Nat.floor v_l) := by
  rcases hvNat with ⟨n, rfl⟩
  have hfl : Nat.floor (n : ℝ) = n := Nat.floor_natCast n
  rcases hbin with rfl | rfl
  · exact ind_nonneg _
  · have hn : k + 1 ≤ n := by exact_mod_cast (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    rw [hfl, ind_of_pos hn]

/-- Simpler `ℕ`-valued indicator soundness: `(k + 1) * a ≤ v` with `a ∈ {0, 1}` enforces
`a ≤ ind (k + 1 ≤ v)` (`main_revision_arxiv.tex:1088`). -/
theorem sparseIndicator_le_ind_nat {v k : ℕ} {a : ℝ}
    (hbin : a = 0 ∨ a = 1) (hlb : ((k : ℝ) + 1) * a ≤ (v : ℝ)) :
    a ≤ ind (k + 1 ≤ v) := by
  rcases hbin with rfl | rfl
  · exact ind_nonneg _
  · have hn : k + 1 ≤ v := by exact_mod_cast (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ (v : ℝ))
    rw [ind_of_pos hn]

/-- Reformulated monotone feasibility cut `1 ≤ ∑ l, a l (v' l)` implies `¬ (v ≤ v')`
(`main_revision_arxiv.tex:1088`). -/
theorem feasCut_of_one_le_sparseIndicatorSum {ι : Type*} [Fintype ι]
    {v v' : ι → ℕ} {a : ι → ℕ → ℝ}
    (hbin : ∀ l, a l (v' l) = 0 ∨ a l (v' l) = 1)
    (hlb : ∀ l, ((v' l : ℝ) + 1) * a l (v' l) ≤ (v l : ℝ))
    (hcut : (1 : ℝ) ≤ ∑ l : ι, a l (v' l)) :
    ¬ (∀ l : ι, v l ≤ v' l) := by
  intro hle
  have hzero : ∀ l : ι, a l (v' l) ≤ 0 := fun l ↦ by
    have h1 := sparseIndicator_le_ind_nat (hbin l) (hlb l)
    have hnot : ¬ (v' l + 1 ≤ v l) := by have := hle l; omega
    rwa [ind_of_neg hnot] at h1
  have hsum : ∑ l : ι, a l (v' l) ≤ 0 := Finset.sum_nonpos fun l _ ↦ hzero l
  linarith

/-- Exact equivalence for canonical indicator sums:
`1 ≤ ∑ l, 1[v' l + 1 ≤ v l] ↔ ¬ (∀ l, v l ≤ v' l)` (`main_revision_arxiv.tex:1088`). -/
theorem one_le_indSum_iff_not_le {ι : Type*} [Fintype ι] (v v' : ι → ℕ) :
    (1 : ℝ) ≤ ∑ l : ι, ind (v' l + 1 ≤ v l) ↔ ¬ (∀ l : ι, v l ≤ v' l) := by
  constructor
  · exact feasCut_of_one_le_sparseIndicatorSum (a := fun l _ ↦ ind (v' l + 1 ≤ v l))
      (fun l ↦ by rw [ind_def]; split_ifs <;> simp)
      fun l ↦ by
        rw [ind_def]; split_ifs with h
        · rw [mul_one]; exact_mod_cast h
        · simp
  · intro hnot
    push Not at hnot
    obtain ⟨l₀, hl₀⟩ := hnot
    have h1 : ind (v' l₀ + 1 ≤ v l₀) = 1 := ind_of_pos (by omega)
    calc (1 : ℝ) = ind (v' l₀ + 1 ≤ v l₀) := h1.symm
      _ ≤ ∑ l : ι, ind (v' l + 1 ≤ v l) :=
          Finset.single_le_sum (fun l _ ↦ ind_nonneg (v' l + 1 ≤ v l)) (Finset.mem_univ l₀)

/-- Sparse indicator reformulation of the monotone optimality cut `(7b)`: `qVal * (1 - ∑ l, a l
(v' l)) ≤ θ` enforces `v ≤ v' → qVal ≤ θ`
(`main_revision_arxiv.tex:1088`). -/
theorem monotoneOptCut_of_sparseIndicatorSum {ι : Type*} [Fintype ι]
    {v v' : ι → ℕ} {a : ι → ℕ → ℝ} {qVal θ : ℝ}
    (hq : 0 ≤ qVal)
    (hbin : ∀ l, a l (v' l) = 0 ∨ a l (v' l) = 1)
    (hlb : ∀ l, ((v' l : ℝ) + 1) * a l (v' l) ≤ (v l : ℝ))
    (hcut : qVal * (1 - ∑ l : ι, a l (v' l)) ≤ θ)
    (hle : ∀ l : ι, v l ≤ v' l) :
    qVal ≤ θ := by
  have hsum : ∑ l : ι, a l (v' l) ≤ 0 := Finset.sum_nonpos fun l _ ↦ by
    have h1 := sparseIndicator_le_ind_nat (hbin l) (hlb l)
    have hnot : ¬ (v' l + 1 ≤ v l) := by have := hle l; omega
    rwa [ind_of_neg hnot] at h1
  nlinarith

/-- Exact equivalence of the canonical sparse indicator optimality cut and `(7b)` whenever
`0 ≤ qVal` and `0 ≤ θ` (`main_revision_arxiv.tex:1088`). -/
theorem monotoneOptCutReal_iff_indSum {ι : Type*} [Fintype ι] (v v' : ι → ℕ)
    {qVal θ : ℝ} (hq : 0 ≤ qVal) (hθ : 0 ≤ θ) :
    qVal * (1 - ∑ l : ι, ind (v' l + 1 ≤ v l)) ≤ θ ↔ ((∀ l : ι, v l ≤ v' l) → qVal ≤ θ) := by
  constructor
  · intro h hle
    exact monotoneOptCut_of_sparseIndicatorSum (a := fun l _ ↦ ind (v' l + 1 ≤ v l)) hq
      (fun l ↦ by rw [ind_def]; split_ifs <;> simp)
      (fun l ↦ by
        rw [ind_def]; split_ifs with h'
        · rw [mul_one]; exact_mod_cast h'
        · simp)
      h hle
  · intro h
    by_cases hle : ∀ l : ι, v l ≤ v' l
    · have hz : ∑ l : ι, ind (v' l + 1 ≤ v l) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ ind_of_neg (by have := hle l; omega)
      rw [hz, sub_zero, mul_one]; exact h hle
    · have h1 : (1 : ℝ) ≤ ∑ l : ι, ind (v' l + 1 ≤ v l) :=
        (one_le_indSum_iff_not_le v v').mpr hle
      have hneg : qVal * (1 - ∑ l : ι, ind (v' l + 1 ≤ v l)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq (by linarith)
      exact hneg.trans hθ

end SparseIndicatorPool

end Papers.arxiv_2508_05863
