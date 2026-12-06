module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Padraig Corcoran, Rhyd Lewis, "An Analysis
   of the Correctness and Computational Complexity of Path Planning in Payment Channel
   Networks", arXiv:2501.11419, https://arxiv.org/abs/2501.11419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import CslibFrontier.Algorithms.Lean.Dijkstra.Memory
public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci.Memory
public import Papers.arxiv_2501_11419.DijkstraCorrectness
import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Operational Client Specification and Potential-Function Core

Shared infrastructure for `Complexity.lean` and `BidirectionalComplexity.lean`:

- `TDNListInstance` and `LNListInstance` adjacency-list representations.
- `predSpec n K V`: `Cslib` Dijkstra `StateTransitionSpec` extended with an explicit `n`-vertex
  predecessor dictionary `Dictionary.spec n n n` (`p : V → Option V`), matching the outputs
  `(c, p)` of Algorithms 1', 1, and 2 (`main.tex:172, 334`).
- `PredOpKind`, `predKind`, `predCharge`, `predRateBound`, `predBudget`, `predMaxCount`.
- Shared potential-function execution judgment `TDNRuns`, functional relaxation `tdnScanPredMap`,
  running loop invariant `GoodTDN` (with `parent_spec` and `reconstruct` bridge to `TDNInv`),
  and `tdnScan_runs`.
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti
open Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.Memory
open Cslib.WordRAM
open Cslib.Algorithms.Dijkstra (ListInstance)
open Cslib.Algorithms.Lean.Dijkstra
  (spec OpKind kind charge)

/-! ## Extended `StateTransitionSpec` with predecessor dictionary `p` -/

/-- Dijkstra interfaces on `Fin n` extended with a predecessor dictionary `Dictionary.spec n n n`
storing parent indices `u.val < n` (`none` when uninitialized). -/
abbrev predSpec (n K V : ℕ) : StateTransitionSpec :=
  product (spec n K V) (Dictionary.spec n n n)

instance instHasStepFnPredSpec (n K V : ℕ) : (predSpec n K V).HasStepFn
    (productStepFn (spec n K V) (Dictionary.spec n n n)
      (productStepFn _ _ IndexedMinPQ.step
        (productStepFn (Dictionary.spec n V n) (AdjacencyList.spec n)
          Dictionary.step AdjacencyList.step))
      Dictionary.step) :=
  instHasStepFnProduct _ _

/-- Operation kinds of `predSpec`, distinguishing predecessor-array accesses `.pred`. -/
inductive PredOpKind where
  /-- A queue insertion. -/
  | insert
  /-- A queue extraction. -/
  | extractMin
  /-- A queue key decrease. -/
  | decreaseKey
  /-- A queue inspection, `isEmpty` or `getKey`. -/
  | inspect
  /-- A lookup or update of the distance map `c`. -/
  | distance
  /-- A query to the adjacency lists of `G^T`. -/
  | graph
  /-- A lookup or update of the predecessor map `p`. -/
  | pred
  deriving DecidableEq, Repr

/-- Classify an operation of `predSpec n K V` by `PredOpKind`. -/
@[expose] def predKind {n K V : ℕ} : (predSpec n K V).Op → PredOpKind
  | .inl (.inl (.insert _ _)) => .insert
  | .inl (.inl .extractMin) => .extractMin
  | .inl (.inl (.decreaseKey _ _)) => .decreaseKey
  | .inl (.inl .isEmpty) | .inl (.inl (.getKey _)) => .inspect
  | .inl (.inr (.inl _)) => .distance
  | .inl (.inr (.inr _)) => .graph
  | .inr _ => .pred

@[simp] theorem predKind_insert {n K V : ℕ} (v : Fin n) (k : ℕ) :
    predKind (K := K) (V := V) (.inl (.inl (.insert v k))) = .insert := rfl
@[simp] theorem predKind_extractMin {n K V : ℕ} :
    predKind (n := n) (K := K) (V := V) (.inl (.inl .extractMin)) = .extractMin := rfl
@[simp] theorem predKind_decreaseKey {n K V : ℕ} (v : Fin n) (k : ℕ) :
    predKind (K := K) (V := V) (.inl (.inl (.decreaseKey v k))) = .decreaseKey := rfl
@[simp] theorem predKind_isEmpty {n K V : ℕ} :
    predKind (n := n) (K := K) (V := V) (.inl (.inl .isEmpty)) = .inspect := rfl
@[simp] theorem predKind_getKey {n K V : ℕ} (v : Fin n) :
    predKind (K := K) (V := V) (.inl (.inl (.getKey v))) = .inspect := rfl
@[simp] theorem predKind_distance {n K V : ℕ} (o : Dictionary.Op n) :
    predKind (n := n) (K := K) (V := V) (.inl (.inr (.inl o))) = .distance := rfl
@[simp] theorem predKind_graph {n K V : ℕ} (o : AdjacencyList.Op n) :
    predKind (n := n) (K := K) (V := V) (.inl (.inr (.inr o))) = .graph := rfl
@[simp] theorem predKind_pred {n K V : ℕ} (o : Dictionary.Op n) :
    predKind (n := n) (K := K) (V := V) (.inr o) = .pred := rfl

/-- Charge of an operation of `predSpec`: priority-queue operations use `pqCharge`, while
distance-map, adjacency-list, and predecessor-map operations each cost one unit. -/
@[expose] def predCharge {n K V : ℕ}
    (pqCharge : IndexedMinPQ.State n → IndexedMinPQ.Op n → ℕ) :
    (predSpec n K V).State → (predSpec n K V).Op → ℕ
  | (s, _), .inl o => charge pqCharge s o
  | _, .inr _ => 1

/-- Weighted operation-count bound for Algorithm 1' and Algorithm 1 over `predSpec`. -/
@[expose] def predRateBound (rate : PredOpKind → ℕ) (n m : ℕ) : ℕ :=
  min (n * rate .insert + n * rate .extractMin + m * rate .decreaseKey +
      (2 * m + 1) * rate .distance + (n + m) * rate .graph + m * rate .pred)
    ((m + 1) * rate .insert + (m + 2) * rate .extractMin + m * rate .decreaseKey +
      (2 * m + 1) * rate .distance + (2 * m + 1) * rate .graph + m * rate .pred)

/-- Expansion of `predRateBound`. -/
theorem predRateBound_eq (rate : PredOpKind → ℕ) (n m : ℕ) :
    predRateBound rate n m =
      min (n * rate .insert + n * rate .extractMin + m * rate .decreaseKey +
          (2 * m + 1) * rate .distance + (n + m) * rate .graph + m * rate .pred)
        ((m + 1) * rate .insert + (m + 2) * rate .extractMin + m * rate .decreaseKey +
          (2 * m + 1) * rate .distance + (2 * m + 1) * rate .graph + m * rate .pred) := rfl

/-- Operation-level budget over `predSpec` when queue operations cost `cI`, `cE`, `cD` and
distance, graph, and predecessor operations cost one unit each. -/
@[expose] def predBudget (cI cE cD n m : ℕ) : ℕ :=
  min (n * cI + n * cE + m * cD + (n + 4 * m + 1))
    ((m + 1) * cI + (m + 2) * cE + m * cD + (5 * m + 2))

/-- Expansion of `predBudget`. -/
theorem predBudget_eq (cI cE cD n m : ℕ) :
    predBudget cI cE cD n m =
      min (n * cI + n * cE + m * cD + (n + 4 * m + 1))
        ((m + 1) * cI + (m + 2) * cE + m * cD + (5 * m + 2)) := rfl

/-- Monotonicity of `predBudget` in all charges and graph size parameters. -/
theorem predBudget_mono {cI cE cD cI' cE' cD' n m n' m' : ℕ} (hI : cI ≤ cI')
    (hE : cE ≤ cE') (hD : cD ≤ cD') (hn : n ≤ n') (hm : m ≤ m') :
    predBudget cI cE cD n m ≤ predBudget cI' cE' cD' n' m' := by
  unfold predBudget
  exact min_le_min (by gcongr) (by gcongr)

/-- Per-kind operation-count upper bound for Algorithm 1' and Algorithm 1 over `predSpec`. -/
@[expose] def predMaxCount (n m : ℕ) : PredOpKind → ℕ
  | .insert => min n (m + 1)
  | .extractMin => min n (m + 2)
  | .decreaseKey => m
  | .inspect => 0
  | .distance => 2 * m + 1
  | .graph => min (n + m) (2 * m + 1)
  | .pred => m

@[simp] theorem predMaxCount_insert (n m : ℕ) : predMaxCount n m .insert = min n (m + 1) := rfl
@[simp] theorem predMaxCount_extractMin (n m : ℕ) :
    predMaxCount n m .extractMin = min n (m + 2) := rfl
@[simp] theorem predMaxCount_decreaseKey (n m : ℕ) : predMaxCount n m .decreaseKey = m := rfl
@[simp] theorem predMaxCount_inspect (n m : ℕ) : predMaxCount n m .inspect = 0 := rfl
@[simp] theorem predMaxCount_distance (n m : ℕ) : predMaxCount n m .distance = 2 * m + 1 := rfl
@[simp] theorem predMaxCount_graph (n m : ℕ) :
    predMaxCount n m .graph = min (n + m) (2 * m + 1) := rfl
@[simp] theorem predMaxCount_pred (n m : ℕ) : predMaxCount n m .pred = m := rfl

/-- Decode a predecessor dictionary `Dictionary.State n` as `Fin n → Option (Fin n)`. -/
@[expose] def predMap {n : ℕ} (pm : Dictionary.State n) (v : Fin n) : Option (Fin n) :=
  match pm v with
  | none => none
  | some u => if h : u < n then some ⟨u, h⟩ else none

@[simp] theorem predMap_empty {n : ℕ} (v : Fin n) : predMap (Dictionary.empty n) v = none := rfl

@[simp] theorem predMap_update_some {n : ℕ} (pm : Dictionary.State n) (v u : Fin n) :
    predMap (Function.update pm v (some u.val)) v = some u := by simp [predMap, u.isLt]

theorem predMap_update_ne {n : ℕ} (pm : Dictionary.State n) {v w : Fin n} (hvw : w ≠ v)
    (x : Option ℕ) : predMap (Function.update pm v x) w = predMap pm w := by
  simp [predMap, Function.update_of_ne hvw]

section LiftedOps

variable {n K V : ℕ}

/-- One call to the indexed min-priority queue `Q`. -/
abbrev pQueue (o : IndexedMinPQ.Op n) :
    (predSpec n K V).Client (IndexedMinPQ.Op.Result o) :=
  PFunctor.FreeM.lift (P := (predSpec n K V).signature) (.inl (.inl o))

/-- Look up the tentative distance `c(v)`. -/
abbrev pGetDist (v : Fin n) : (predSpec n K V).Client (Option ℕ) :=
  PFunctor.FreeM.lift (P := (predSpec n K V).signature) (.inl (.inr (.inl (.query v))))

/-- Set the tentative distance `c(v) := d`. -/
abbrev pSetDist (v : Fin n) (d : ℕ) : (predSpec n K V).Client Unit :=
  PFunctor.FreeM.lift (P := (predSpec n K V).signature) (.inl (.inr (.inl (.insert v d))))

/-- Query the out-degree of `u` in `G^T`. -/
abbrev pDegree (u : Fin n) : (predSpec n K V).Client ℕ :=
  PFunctor.FreeM.lift (P := (predSpec n K V).signature) (.inl (.inr (.inr (.degree u))))

/-- Query the `i`-th outgoing arc from `u` in `G^T`. -/
abbrev pEdge (u : Fin n) (i : ℕ) : (predSpec n K V).Client (Fin n × ℕ) :=
  PFunctor.FreeM.lift (P := (predSpec n K V).signature) (.inl (.inr (.inr (.edge u i))))

/-- Record the predecessor `p(v) := u`. -/
abbrev pSetPred (v u : Fin n) : (predSpec n K V).Client Unit :=
  PFunctor.FreeM.lift (P := (predSpec n K V).signature) (.inr (.insert v u.val))

end LiftedOps

/-! ## Adjacency-list TDN and LN instances -/

/-- An adjacency-list time-dependent network (TDN) on `Fin n` with transpose-graph adjacency lists
`adj`, time-dependent extended travel-time function `travelTime` (`none` = `∞`, `some d` = finite
delay `d`), start vertex `start` (`t`), target vertex `goal` (`s`), and departure time `depart`
(`a`). -/
@[ext]
structure TDNListInstance where
  /-- Number of vertices `|V|`. -/
  n : ℕ
  /-- Outgoing adjacency lists of the transpose graph `G^T`. -/
  adj : Fin n → List (Fin n × ℕ)
  /-- Time-dependent arc travel time (`none` represents `∞`). -/
  travelTime : Fin n → Fin n → ℕ → Option ℕ
  /-- Search origin `t` in `G^T`. -/
  start : Fin n
  /-- Search destination `s` in `G^T`. -/
  goal : Fin n
  /-- Initial departure time / payment amount `a`. -/
  depart : ℕ

namespace TDNListInstance

/-- Total number of directed arcs `|E| = ∑ u, (adj u).length`. -/
@[expose] def m (T : TDNListInstance) : ℕ := ∑ u : Fin T.n, (T.adj u).length

/-- Explicit sum formula for `TDNListInstance.m`. -/
theorem m_eq_sum (T : TDNListInstance) : T.m = ∑ u : Fin T.n, (T.adj u).length := rfl

/-- Underlying `Cslib.Algorithms.Dijkstra.ListInstance` carrying `n`, `adj`, and `start`. -/
abbrev toListInstance (T : TDNListInstance) : ListInstance where
  n := T.n
  adj := T.adj
  source := T.start

/-- Underlying mathematical `TimeDependentNetwork (Fin T.n) ℕ` from `Defs.lean`. -/
abbrev toTDN (T : TDNListInstance) : TimeDependentNetwork (Fin T.n) ℕ where
  graph := ⟨fun u v => ∃ c, (v, c) ∈ T.adj u⟩
  travelTime u v x := (T.travelTime u v x).elim ⊤ (↑)

/-- Initial state of `spec T.n K V` for `T`: empty priority queue, empty distance table, and
adjacency lists `T.adj`. -/
abbrev init {K V : ℕ} (T : TDNListInstance) : (spec T.n K V).State :=
  Cslib.Algorithms.Lean.Dijkstra.init T.toListInstance

/-- Initial state of `predSpec T.n K V` for `T`: `T.init` paired with an empty predecessor map
`Dictionary.empty T.n`. -/
abbrev predInit {K V : ℕ} (T : TDNListInstance) : (predSpec T.n K V).State :=
  (T.init, Dictionary.empty T.n)

/-- Explicit tuple form of `TDNListInstance.predInit`. -/
theorem predInit_eq_tuple {K V : ℕ} (T : TDNListInstance) :
    T.predInit (K := K) (V := V) =
      ((IndexedMinPQ.empty T.n, Dictionary.empty T.n, T.adj), Dictionary.empty T.n) := rfl

/-- Explicit triple form of `TDNListInstance.init`. -/
theorem init_eq_tuple {K V : ℕ} (T : TDNListInstance) :
    T.init (K := K) (V := V) = (IndexedMinPQ.empty T.n, Dictionary.empty T.n, T.adj) := rfl

/-- `TDNListInstance.init` coincides with `Cslib.Algorithms.Lean.Dijkstra.init`. -/
theorem init_eq_dijkstra {K V : ℕ} (T : TDNListInstance) :
    T.init (K := K) (V := V) = Cslib.Algorithms.Lean.Dijkstra.init T.toListInstance := rfl

/-- Postcondition stating that the distance table `c` records the exact optimal TDN cost from
`T.start` to `T.goal` (or `none` iff no finite-time walk exists) and, when reachable, the
predecessor table `p` reconstructs a simple minimum-time path from `T.start` to `T.goal`, while
preserving `T.adj`. -/
abbrev HasGoalDist {K V : ℕ} (T : TDNListInstance) (s : (predSpec T.n K V).State) : Prop :=
  s.1.2.2 = T.adj ∧
    ((s.1.2.1 T.goal = none ∧
        ∀ q : ArrowWalk T.toTDN.graph.AdjHom T.start T.goal,
          tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ⊤) ∨
      (∃ d : ℕ, s.1.2.1 T.goal = some d ∧
        ∃ q : ArrowWalk T.toTDN.graph.AdjHom T.start T.goal,
          reconstructWalk T.toTDN.graph (predMap s.2) T.start T.n T.goal = some q ∧
          q.IsPath ∧
          tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ((T.depart + d : ℕ) : WithTop ℕ) ∧
          IsMinTimeTDNPath T.toTDN T.start T.goal T.depart q))

end TDNListInstance

/-- An adjacency-list Lightning Network transpose instance on `Fin n` with integer-valued fee map
`fee` and arc balances `balance`. -/
@[ext]
structure LNListInstance where
  /-- Number of vertices `|V|`. -/
  n : ℕ
  /-- Outgoing adjacency lists of the transpose graph `G^T`. -/
  adj : Fin n → List (Fin n × ℕ)
  /-- Transpose fee map `f'((u, v), x)` for `x : ℕ`. -/
  fee : Fin n → Fin n → ℕ → ℕ
  /-- Transpose arc balance map `b'(u, v)`. -/
  balance : Fin n → Fin n → ℕ
  /-- Search origin `t` in `G^T`. -/
  start : Fin n
  /-- Search destination `s` in `G^T`. -/
  goal : Fin n
  /-- Payment amount `a`. -/
  depart : ℕ

namespace LNListInstance

/-- Total number of directed arcs `|E| = ∑ u, (adj u).length`. -/
@[expose] def m (L : LNListInstance) : ℕ := ∑ u : Fin L.n, (L.adj u).length

/-- Sum expression for the arc count `L.m`. -/
theorem m_eq_sum (L : LNListInstance) : L.m = ∑ u : Fin L.n, (L.adj u).length := rfl

/-- Underlying `TDNListInstance` with balance-barrier travel time `f^∞`. -/
abbrev toBarrierTDN (L : LNListInstance) : TDNListInstance where
  n := L.n
  adj := L.adj
  travelTime u v x := if x ≤ L.balance u v then some (L.fee u v x) else none
  start := L.start
  goal := L.goal
  depart := L.depart

/-- Maximum finite fee evaluated on any feasible arc-amount pair `(u, v, x)` with `x ≤ b'(u, v)`.
Automatically finite because every channel balance `b'(u, v)` is finite. -/
def maxFeasibleFee (L : LNListInstance) : ℕ :=
  (Finset.univ : Finset (Fin L.n)).sup fun u =>
    ((L.adj u).map fun e => (Finset.Iic (L.balance u e.1)).sup fun x => L.fee u e.1 x).foldr max 0

/-- Every feasible arc-amount evaluation `L.fee u v x` (`x ≤ L.balance u v`) is bounded by
`L.maxFeasibleFee`. -/
theorem le_maxFeasibleFee (L : LNListInstance) {u v : Fin L.n} {c x : ℕ}
    (hmem : (v, c) ∈ L.adj u) (hbal : x ≤ L.balance u v) :
    L.fee u v x ≤ L.maxFeasibleFee := by
  have h1 : L.fee u v x ≤ (Finset.Iic (L.balance u v)).sup fun y => L.fee u v y :=
    Finset.le_sup (f := fun y => L.fee u v y) (Finset.mem_Iic.mpr hbal)
  have hmem_map : ((Finset.Iic (L.balance u v)).sup fun y => L.fee u v y) ∈
      (L.adj u).map fun e => (Finset.Iic (L.balance u e.1)).sup fun y => L.fee u e.1 y :=
    List.mem_map.mpr ⟨(v, c), hmem, rfl⟩
  have h2 : ∀ (xs : List ℕ) (z : ℕ), z ∈ xs → z ≤ xs.foldr max 0 := by
    intro xs z hz
    induction xs with
    | nil => cases hz
    | cons a as ih =>
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_max_left _ _
      · exact (ih hz').trans (le_max_right _ _)
  have h3 : ((L.adj u).map fun e =>
        (Finset.Iic (L.balance u e.1)).sup fun y => L.fee u e.1 y).foldr max 0 ≤
      L.maxFeasibleFee :=
    Finset.le_sup (f := fun w : Fin L.n =>
      ((L.adj w).map fun e =>
        (Finset.Iic (L.balance w e.1)).sup fun y => L.fee w e.1 y).foldr max 0)
      (Finset.mem_univ u)
  exact h1.trans ((h2 _ _ hmem_map).trans h3)

/-- Consistency of `L.fee` implies extended consistency of `L.toBarrierTDN`. -/
theorem toBarrierTDN_isConsistent (L : LNListInstance)
    (hcons : IsConsistentFee L.toBarrierTDN.toTDN.graph L.fee) :
    IsConsistentExtFee L.toBarrierTDN.toTDN.graph L.toBarrierTDN.toTDN.travelTime := by
  have hbar : L.toBarrierTDN.toTDN.travelTime =
      withBarrier L.balance L.fee := by
    funext u v x
    by_cases h : x ≤ L.balance u v
    · simp [h]
    · simp [h]
  rw [hbar]
  exact withBarrier_isConsistent hcons

/-- Every finite travel time in `L.toBarrierTDN` is bounded by `L.maxFeasibleFee`. -/
theorem toBarrierTDN_travelTime_le (L : LNListInstance) {u v : Fin L.n} {b x c : ℕ}
    (hmem : (v, b) ∈ L.adj u) (ht : L.toBarrierTDN.travelTime u v x = some c) :
    c ≤ L.maxFeasibleFee := by
  dsimp only [toBarrierTDN] at ht
  split_ifs at ht with hbal
  · exact Option.some.inj ht ▸ L.le_maxFeasibleFee hmem hbal

end LNListInstance

/-! ## Operational `tdnRelaxEdge` / `tdnScan` with predecessor updates -/

section TDNClientOps

variable {n K V : ℕ}

/-- Relax the `i`-th outgoing arc from `u` at tentative cost `du` in **Algorithm 1'**
(Definition 2, `main.tex:238-240`), updating both `c(v)` and `p(v)`. -/
@[expose] def tdnRelaxEdge (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du i : ℕ) : (predSpec n K V).Client Unit := do
  let (v, _) ← pEdge u i
  match travelTime u v (depart + du) with
  | none => pure ()
  | some c =>
    match ← pGetDist v with
    | none =>
      pSetDist v (du + c)
      pSetPred v u
      pQueue (.insert v (du + c))
    | some dv =>
      if du + c < dv then
        pSetDist v (du + c)
        pSetPred v u
        pQueue (.decreaseKey v (du + c))

/-- Relax all outgoing arcs of `u` in **Algorithm 1'**. -/
@[expose] def tdnScan (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) : (predSpec n K V).Client Unit := do
  let d ← pDegree u
  (List.range d).forM (tdnRelaxEdge travelTime depart u du)

/-- Unfolding equation for `tdnRelaxEdge`. -/
theorem tdnRelaxEdge_eq (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du i : ℕ) :
    tdnRelaxEdge (K := K) (V := V) travelTime depart u du i = (do
      let (v, _) ← pEdge u i
      match travelTime u v (depart + du) with
      | none => pure ()
      | some c =>
        match ← pGetDist v with
        | none =>
          pSetDist v (du + c)
          pSetPred v u
          pQueue (.insert v (du + c))
        | some dv =>
          if du + c < dv then
            pSetDist v (du + c)
            pSetPred v u
            pQueue (.decreaseKey v (du + c))) := rfl

/-- Unfolding equation for `tdnScan`. -/
theorem tdnScan_eq (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) :
    tdnScan (K := K) (V := V) travelTime depart u du = (do
      let d ← pDegree u
      (List.range d).forM (tdnRelaxEdge travelTime depart u du)) := rfl

end TDNClientOps

/-! ## Shared potential-function complexity and TDN invariant core -/

section ComplexityCore

variable {n K V : ℕ} (rate : PredOpKind → ℕ) {pU pQ : ℕ}

/-- Weighted sum of operation rates across a history of `predSpec n K V`. -/
@[expose] def opWeight (hist : List (predSpec n K V).Op) : ℕ :=
  (hist.map fun o => rate (predKind o)).sum

/-- Number of unreached vertices (`dm v = none`) in a distance map. -/
@[expose] def unreachedCount (dm : Dictionary.State n) : ℕ :=
  (Finset.univ.filter fun v => dm v = none).card

/-- Every vertex is unreached in `Dictionary.empty n`. -/
theorem unreachedCount_empty (n : ℕ) : unreachedCount (Dictionary.empty n) = n := by
  simp [unreachedCount, Dictionary.empty]

/-- Amortized potential `pU * (# unreached) + pQ * (# queued)` on states of `predSpec n K V`. -/
@[expose] def tdnPot (pU pQ : ℕ) (s : (predSpec n K V).State) : ℕ :=
  pU * unreachedCount s.1.2.1 + pQ * (IndexedMinPQ.dom s.1.1).card

/-- Component evaluation of `tdnPot` on any state of `predSpec n K V`. -/
theorem tdnPot_eq (pU pQ : ℕ) (s : (predSpec n K V).State) :
    tdnPot (K := K) (V := V) pU pQ s =
      pU * unreachedCount s.1.2.1 + pQ * (IndexedMinPQ.dom s.1.1).card := rfl

/-- Amortized execution judgment: client `p` from `s` is admissible, reaches `s'`, and has
weighted rate at most `b` relative to `tdnPot pU pQ`. -/
abbrev TDNRuns (pU pQ : ℕ) (s : (predSpec n K V).State) (p : (predSpec n K V).Client Unit)
    (s' : (predSpec n K V).State) (b : ℕ) : Prop :=
  (predSpec n K V).ValidHistory s ((predSpec n K V).clientHistory s p) ∧
    (predSpec n K V).clientState s p = s' ∧
    opWeight rate ((predSpec n K V).clientHistory s p) + tdnPot pU pQ s' ≤ b + tdnPot pU pQ s

/-- Per-edge amortized rate for Algorithm 1' and Algorithm 1 over `predSpec`. -/
@[expose] def tdnEdgeRate (pU pQ : ℕ) : ℕ :=
  rate .graph + 2 * rate .distance + rate .pred + rate .decreaseKey + (rate .insert + pQ - pU)

/-- Expansion of `tdnEdgeRate` into individual operation rates. -/
theorem tdnEdgeRate_eq (pU pQ : ℕ) :
    tdnEdgeRate rate pU pQ =
      rate .graph + 2 * rate .distance + rate .pred + rate .decreaseKey +
        (rate .insert + pQ - pU) := rfl

/-- Additivity of `opWeight` over list append. -/
theorem opWeight_append (xs ys : List (predSpec n K V).Op) :
    opWeight rate (xs ++ ys) = opWeight rate xs + opWeight rate ys := by
  simp only [opWeight, List.map_append, List.sum_append]

/-- Cons law for `opWeight`. -/
theorem opWeight_cons (o : (predSpec n K V).Op) (xs : List (predSpec n K V).Op) :
    opWeight rate (o :: xs) = rate (predKind o) + opWeight rate xs := by
  simp only [opWeight, List.map_cons, List.sum_cons]

/-- Empty history has zero `opWeight`. -/
theorem opWeight_nil : opWeight rate ([] : List (predSpec n K V).Op) = 0 := by rfl

/-- Bind expansion for `runClient` on `predSpec n K V`. -/
theorem spec_runClient_bind {α β : Type} (s : (predSpec n K V).State)
    (p : (predSpec n K V).Client α) (k : α → (predSpec n K V).Client β) :
    (predSpec n K V).runClient s (p >>= k) =
      ((predSpec n K V).clientResult ((predSpec n K V).clientState s p)
          (k ((predSpec n K V).clientResult s p)),
        (predSpec n K V).clientState ((predSpec n K V).clientState s p)
          (k ((predSpec n K V).clientResult s p)),
        (predSpec n K V).clientHistory s p ++
          (predSpec n K V).clientHistory ((predSpec n K V).clientState s p)
            (k ((predSpec n K V).clientResult s p))) :=
  StateTransitionSpec.runClient_bind p k s

/-- `runClient` equation for `pQueue (.insert v d) >>= k`. -/
theorem spec_runClient_insert_bind {α : Type} (s : (predSpec n K V).State) (v : Fin n) (d : ℕ)
    (k : Unit → (predSpec n K V).Client α) :
    (predSpec n K V).runClient s ((pQueue (.insert v d) : (predSpec n K V).Client Unit) >>= k) =
      let (r, s', os) :=
        (predSpec n K V).runClient ((Function.update s.1.1 v (some d), s.1.2), s.2) (k ())
      (r, s', .inl (.inl (.insert v d)) :: os) := by rfl

private theorem spec_runClient_insert (s : (predSpec n K V).State) (v : Fin n) (d : ℕ) :
    (predSpec n K V).runClient (α := Unit) s (pQueue (.insert v d)) =
      ((), ((Function.update s.1.1 v (some d), s.1.2), s.2), [.inl (.inl (.insert v d))]) := rfl

private theorem spec_runClient_decreaseKey (s : (predSpec n K V).State) (v : Fin n) (d : ℕ) :
    (predSpec n K V).runClient (α := Unit) s (pQueue (.decreaseKey v d)) =
      ((), ((Function.update s.1.1 v (some d), s.1.2), s.2),
        [.inl (.inl (.decreaseKey v d))]) := rfl

private theorem spec_runClient_getDist_bind {α : Type} (s : (predSpec n K V).State) (v : Fin n)
    (k : Option ℕ → (predSpec n K V).Client α) :
    (predSpec n K V).runClient s (pGetDist v >>= k) =
      let (r, s', os) := (predSpec n K V).runClient s (k (s.1.2.1 v))
      (r, s', .inl (.inr (.inl (.query v))) :: os) := rfl

/-- `runClient` equation for `pSetDist v d >>= k`. -/
theorem spec_runClient_setDist_bind {α : Type} (s : (predSpec n K V).State) (v : Fin n) (d : ℕ)
    (k : Unit → (predSpec n K V).Client α) :
    (predSpec n K V).runClient s (pSetDist v d >>= k) =
      let (r, s', os) :=
        (predSpec n K V).runClient
          ((s.1.1, Function.update s.1.2.1 v (some d), s.1.2.2), s.2) (k ())
      (r, s', .inl (.inr (.inl (.insert v d))) :: os) := by rfl

/-- `runClient` equation for standalone `pSetDist v d`. -/
theorem spec_runClient_setDist (s : (predSpec n K V).State) (v : Fin n) (d : ℕ) :
    (predSpec n K V).runClient (α := Unit) s (pSetDist v d) =
      ((), ((s.1.1, Function.update s.1.2.1 v (some d), s.1.2.2), s.2),
        [.inl (.inr (.inl (.insert v d)))]) := by rfl

/-- `runClient` equation for `pSetPred v u >>= k`. -/
theorem spec_runClient_setPred_bind {α : Type} (s : (predSpec n K V).State) (v u : Fin n)
    (k : Unit → (predSpec n K V).Client α) :
    (predSpec n K V).runClient s (pSetPred v u >>= k) =
      let (r, s', os) :=
        (predSpec n K V).runClient (s.1, Function.update s.2 v (some u.val)) (k ())
      (r, s', .inr (.insert v u.val) :: os) := by rfl

/-- `runClient` equation for standalone `pSetPred v u`. -/
theorem spec_runClient_setPred (s : (predSpec n K V).State) (v u : Fin n) :
    (predSpec n K V).runClient (α := Unit) s (pSetPred v u) =
      ((), (s.1, Function.update s.2 v (some u.val)), [.inr (.insert v u.val)]) := by rfl

/-- `runClient` equation for `pEdge u i >>= k`. -/
theorem spec_runClient_edge_bind {α : Type} (s : (predSpec n K V).State) (u : Fin n) (i : ℕ)
    (k : Fin n × ℕ → (predSpec n K V).Client α) :
    (predSpec n K V).runClient s (pEdge u i >>= k) =
      let (r, s', os) :=
        (predSpec n K V).runClient s (k (AdjacencyList.step s.1.2.2 (.edge u i)).2)
      (r, s', .inl (.inr (.inr (.edge u i))) :: os) := by rfl

/-- `runClient` equation for `pDegree u >>= k`. -/
theorem spec_runClient_degree_bind {α : Type} (s : (predSpec n K V).State) (u : Fin n)
    (k : ℕ → (predSpec n K V).Client α) :
    (predSpec n K V).runClient s (pDegree u >>= k) =
      let (r, s', os) := (predSpec n K V).runClient s (k (s.1.2.2 u).length)
      (r, s', .inl (.inr (.inr (.degree u))) :: os) := by rfl

/-- Sequential composition for `TDNRuns`. -/
theorem TDNRuns.bind {s s₁ s₂ : (predSpec n K V).State} {p q : (predSpec n K V).Client Unit}
    {b₁ b₂ : ℕ} (h₁ : TDNRuns rate pU pQ s p s₁ b₁) (h₂ : TDNRuns rate pU pQ s₁ q s₂ b₂) :
    TDNRuns rate pU pQ s (p >>= fun _ => q) s₂ (b₁ + b₂) := by
  rcases h₁ with ⟨hv₁, hs₁, hw₁⟩; rcases h₂ with ⟨hv₂, hs₂, hw₂⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.validHistory_append,
      StateTransitionSpec.run_runClient, hs₁]
    exact ⟨hv₁, hv₂⟩
  · rw [StateTransitionSpec.clientState_bind, hs₁]; exact hs₂
  · rw [StateTransitionSpec.clientHistory_bind, hs₁, opWeight_append]; omega

/-- Trivial `TDNRuns` judgment for `pure ()`. -/
theorem TDNRuns.pure (s : (predSpec n K V).State) : TDNRuns rate pU pQ s (pure ()) s 0 :=
  ⟨trivial, rfl, le_rfl⟩

/-- Monotonicity of `TDNRuns` in the rate bound. -/
theorem TDNRuns.mono {s s' : (predSpec n K V).State} {p : (predSpec n K V).Client Unit}
    {b b' : ℕ} (h : TDNRuns rate pU pQ s p s' b) (hb : b ≤ b') :
    TDNRuns rate pU pQ s p s' b' :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-- Construct `TDNRuns` from an explicit `runClient` evaluation. -/
theorem TDNRuns.of_runClient {s s' : (predSpec n K V).State} {p : (predSpec n K V).Client Unit}
    {hist : List (predSpec n K V).Op} {b : ℕ}
    (h : (predSpec n K V).runClient s p = ((), s', hist))
    (hv : (predSpec n K V).ValidHistory s hist)
    (hw : opWeight rate hist + tdnPot pU pQ s' ≤ b + tdnPot pU pQ s) :
    TDNRuns rate pU pQ s p s' b := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState,
    h, hv, hw]

/-- Lift one primitive operation followed by a continuation into `TDNRuns`. -/
theorem TDNRuns.lift_bind {s s' : (predSpec n K V).State} (o : (predSpec n K V).Op)
    {k : (predSpec n K V).Result o → (predSpec n K V).Client Unit} {b B : ℕ}
    (hv : (predSpec n K V).valid s o)
    (h : TDNRuns rate pU pQ ((predSpec n K V).stepFn s o).1
      (k ((predSpec n K V).stepFn s o).2) s' b)
    (hB : rate (predKind o) + tdnPot pU pQ ((predSpec n K V).stepFn s o).1 + b ≤
      B + tdnPot pU pQ s) :
    TDNRuns rate pU pQ s (PFunctor.FreeM.lift o >>= k) s' B := by
  rcases h with ⟨hvh, hst, hw⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [StateTransitionSpec.clientHistory, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons]
      using ⟨hv, hvh⟩
  · simpa only [StateTransitionSpec.clientState, StateTransitionSpec.runClient_lift_bind']
      using hst
  · simp only [StateTransitionSpec.clientHistory] at hw ⊢
    rw [StateTransitionSpec.runClient_lift_bind']; dsimp only; rw [opWeight_cons]; omega

/-- Lift a read-only primitive operation followed by a continuation into `TDNRuns`. -/
theorem TDNRuns.lift_bind_of_eq {s s' : (predSpec n K V).State} (o : (predSpec n K V).Op)
    {k : (predSpec n K V).Result o → (predSpec n K V).Client Unit} {b : ℕ}
    (hv : (predSpec n K V).valid s o)
    (hs : ((predSpec n K V).stepFn s o).1 = s)
    (h : TDNRuns rate pU pQ ((predSpec n K V).stepFn s o).1
      (k ((predSpec n K V).stepFn s o).2) s' b) :
    TDNRuns rate pU pQ s (PFunctor.FreeM.lift o >>= k) s' (rate (predKind o) + b) :=
  TDNRuns.lift_bind rate o hv h (by rw [hs]; omega)

private def relaxOpt (x : ℕ) : Option ℕ → Option ℕ
  | none => some x
  | some d => some (min x d)

/-- Priority queue synchronized with settled set `S` and distance map `dm`. -/
@[expose] def syncQ (S : Finset (Fin n)) (dm : Dictionary.State n) : IndexedMinPQ.State n :=
  fun v => if v ∈ S then none else dm v

/-- Pointwise characterization of `syncQ S dm` on settled and unsettled vertices. -/
theorem syncQ_apply (S : Finset (Fin n)) (dm : Dictionary.State n) (v : Fin n) :
    syncQ S dm v = if v ∈ S then none else dm v := rfl

/-- Reaching an unreached vertex decreases `unreachedCount` by `1`. -/
theorem unreachedCount_update_of_none {dm : Dictionary.State n} {v : Fin n} (hv : dm v = none)
    (x : ℕ) : unreachedCount (Function.update dm v (some x)) + 1 = unreachedCount dm := by
  have h1 : (Finset.univ.filter fun w => Function.update dm v (some x) w = none) =
      (Finset.univ.filter fun w => dm w = none).erase v := by
    ext w
    rcases eq_or_ne w v with rfl | hne <;> simp [Function.update_of_ne, *]
  rw [unreachedCount, h1, Finset.card_erase_add_one (by simp [hv])]; rfl

/-- Updating an already-reached vertex preserves `unreachedCount`. -/
theorem unreachedCount_update_of_some {dm : Dictionary.State n} {v : Fin n} {d : ℕ}
    (hv : dm v = some d) (x : ℕ) :
    unreachedCount (Function.update dm v (some x)) = unreachedCount dm := by
  rw [unreachedCount, unreachedCount]; congr 1; ext w
  rcases eq_or_ne w v with rfl | hne
  · simp [hv]
  · simp [Function.update_of_ne hne]

/-- Setting any vertex's distance never increases `unreachedCount`. -/
theorem unreachedCount_update_le (dm : Dictionary.State n) (v : Fin n) (x : ℕ) :
    unreachedCount (Function.update dm v (some x)) ≤ unreachedCount dm := by
  rcases h : dm v with _ | d
  · have := unreachedCount_update_of_none h x; omega
  · exact (unreachedCount_update_of_some h x).le

private theorem syncQ_update {S : Finset (Fin n)} {dm : Dictionary.State n} {v : Fin n}
    (hv : v ∉ S) (x : Option ℕ) :
    Function.update (syncQ S dm) v x = syncQ S (Function.update dm v x) := by
  funext w
  rcases eq_or_ne w v with rfl | hne <;> simp [syncQ, Function.update_of_ne, *]

/-- If `dm v = none`, then the domain of `dm` has strictly fewer than `n` vertices. -/
theorem dict_card_dom_lt {dm : Dictionary.State n} {v : Fin n} (hv : dm v = none) :
    (Dictionary.dom dm).card < n := by
  have hss : Dictionary.dom dm ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
      have : v ∈ Dictionary.dom dm := heq ▸ Finset.mem_univ v
      simp [Dictionary.dom, hv] at this⟩
  simpa using Finset.card_lt_card hss

private def tdnRelaxOpt (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) (cur : Option ℕ) : Option ℕ :=
  match travelTime u v (depart + du) with
  | none => cur
  | some c => relaxOpt (du + c) cur

/-- Functional specification of relaxing the list `es` of outgoing edges from `(u, du)` on the
distance map `dm`. -/
def tdnScanMap (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n) :
    Dictionary.State n :=
  es.foldl (fun dm (v, _) => Function.update dm v (tdnRelaxOpt travelTime depart u du v (dm v))) dm

private def tdnRelaxStep (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) (st : Dictionary.State n × Dictionary.State n) :
    Dictionary.State n × Dictionary.State n :=
  match travelTime u v (depart + du) with
  | none => st
  | some c =>
    match st.1 v with
    | none => (Function.update st.1 v (some (du + c)), Function.update st.2 v (some u.val))
    | some dv =>
      if du + c < dv then
        (Function.update st.1 v (some (du + c)), Function.update st.2 v (some u.val))
      else st

/-- Joint functional specification of relaxing `es` from `(u, du)` on `(dm, pm)`. -/
def tdnScanPredMap (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ))
    (st : Dictionary.State n × Dictionary.State n) :
    Dictionary.State n × Dictionary.State n :=
  es.foldl (fun st (v, _) => tdnRelaxStep travelTime depart u du v st) st

private theorem tdnRelaxStep_fst (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) (st : Dictionary.State n × Dictionary.State n) :
    (tdnRelaxStep travelTime depart u du v st).1 =
      Function.update st.1 v (tdnRelaxOpt travelTime depart u du v (st.1 v)) := by
  unfold tdnRelaxStep tdnRelaxOpt
  cases travelTime u v (depart + du) with
  | none => simp [Function.update_eq_self]
  | some c =>
    cases h : st.1 v with
    | none => rfl
    | some dv =>
      dsimp only [relaxOpt]
      split_ifs with hlt
      · simp [min_eq_left hlt.le]
      · simp [h, min_eq_right (Nat.le_of_not_lt hlt)]

/-- The distance component of `tdnScanPredMap` coincides with `tdnScanMap`. -/
theorem tdnScanPredMap_fst (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm pm : Dictionary.State n) :
    (tdnScanPredMap travelTime depart u du es (dm, pm)).1 =
      tdnScanMap travelTime depart u du es dm := by
  induction es generalizing dm pm with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨v, _⟩ := e
    simp only [tdnScanPredMap, tdnScanMap, List.foldl_cons]
    change (tdnScanPredMap travelTime depart u du es
      (tdnRelaxStep travelTime depart u du v (dm, pm))).1 = _
    rw [← Prod.mk.eta (p := tdnRelaxStep travelTime depart u du v (dm, pm)),
      ih _ _, tdnRelaxStep_fst]
    rfl

private theorem tdnScanPredMap_append_singleton (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (v : Fin n) (b : ℕ)
    (st : Dictionary.State n × Dictionary.State n) :
    tdnScanPredMap travelTime depart u du (es ++ [(v, b)]) st =
      tdnRelaxStep travelTime depart u du v
        (tdnScanPredMap travelTime depart u du es st) := by
  rw [tdnScanPredMap, List.foldl_append]
  rfl

private theorem tdnRelaxEdge_runs (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (S : Finset (Fin n)) (dm pm : Dictionary.State n) (adj : AdjacencyList.State n)
    {u v : Fin n} {du b i : ℕ} (hi : i < (adj u).length) (hvb : (adj u)[i] = (v, b))
    (hS : ∀ c, travelTime u v (depart + du) = some c → v ∈ S →
      ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ c, travelTime u v (depart + du) = some c → du + c ≤ K ∧ du + c < V) :
    let st' := tdnRelaxStep travelTime depart u du v (dm, pm)
    TDNRuns rate pU pQ ((syncQ S dm, dm, adj), pm)
      (tdnRelaxEdge (K := K) (V := V) travelTime depart u du i)
      ((syncQ S st'.1, st'.1, adj), st'.2)
      (tdnEdgeRate rate pU pQ) := by
  rcases ht : travelTime u v (depart + du) with _ | c
  · have hrun : (predSpec n K V).runClient ((syncQ S dm, dm, adj), pm)
        (tdnRelaxEdge travelTime depart u du i) =
        ((), ((syncQ S dm, dm, adj), pm), [.inl (.inr (.inr (.edge u i)))]) := by
      simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb, ht]
      rfl
    have hst : tdnRelaxStep travelTime depart u du v (dm, pm) = (dm, pm) := by
      simp [tdnRelaxStep, ht]
    rw [hst]
    refine TDNRuns.of_runClient rate hrun ?_ ?_
    · simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, hi]
    · simp only [opWeight_cons rate, opWeight_nil rate, predKind, tdnEdgeRate]
      omega
  · obtain ⟨hK, hV⟩ := hbound c ht
    rcases hdm : dm v with _ | dv
    · have hvS : v ∉ S := fun h => by obtain ⟨dv, h1, _⟩ := hS c ht h; simp [hdm] at h1
      have hrun : (predSpec n K V).runClient ((syncQ S dm, dm, adj), pm)
          (tdnRelaxEdge travelTime depart u du i) =
          ((), ((Function.update (syncQ S dm) v (some (du + c)),
            Function.update dm v (some (du + c)), adj),
            Function.update pm v (some u.val)),
            [.inl (.inr (.inr (.edge u i))), .inl (.inr (.inl (.query v))),
              .inl (.inr (.inl (.insert v (du + c)))), .inr (.insert v u.val),
              .inl (.inl (.insert v (du + c)))]) := by
        simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb, ht,
          spec_runClient_getDist_bind, hdm, spec_runClient_setDist_bind,
          spec_runClient_setPred_bind, spec_runClient_insert]
      have hq : (IndexedMinPQ.dom (syncQ S (Function.update dm v (some (du + c))))).card =
          (IndexedMinPQ.dom (syncQ S dm)).card + 1 := by
        rw [← syncQ_update hvS, IndexedMinPQ.dom_insert, Finset.card_insert_of_notMem]
        simp [syncQ, hvS, hdm]
      rw [syncQ_update hvS] at hrun
      have hst : tdnRelaxStep travelTime depart u du v (dm, pm) =
          (Function.update dm v (some (du + c)), Function.update pm v (some u.val)) := by
        simp [tdnRelaxStep, ht, hdm]
      rw [hst]
      refine TDNRuns.of_runClient rate hrun ?_ ?_
      · have hpm_v : (Dictionary.dom pm).card < n ∨ (pm v).isSome := by
          rcases hpm : pm v with _ | _ <;> [exact Or.inl (dict_card_dom_lt hpm); exact Or.inr rfl]
        simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, Dictionary.valid,
          IndexedMinPQ.valid, hi, hvb, hdm, dict_card_dom_lt hdm, hV, hK, syncQ, hvS, u.isLt,
          hpm_v]
      · have := unreachedCount_update_of_none hdm (du + c)
        simp only [opWeight_cons rate, opWeight_nil rate, tdnPot, hq, ← this, Nat.mul_succ,
          predKind, tdnEdgeRate]
        omega
    · by_cases hlt : du + c < dv
      · have hvS : v ∉ S := fun h => by
          obtain ⟨dv', h1, h2⟩ := hS c ht h
          rw [hdm, Option.some_inj] at h1
          omega
        have hrun : (predSpec n K V).runClient ((syncQ S dm, dm, adj), pm)
            (tdnRelaxEdge travelTime depart u du i) =
            ((), ((Function.update (syncQ S dm) v (some (du + c)),
              Function.update dm v (some (du + c)), adj),
              Function.update pm v (some u.val)),
              [.inl (.inr (.inr (.edge u i))), .inl (.inr (.inl (.query v))),
                .inl (.inr (.inl (.insert v (du + c)))), .inr (.insert v u.val),
                .inl (.inl (.decreaseKey v (du + c)))]) := by
          simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb,
            ht, spec_runClient_getDist_bind, hdm, hlt, ite_true, spec_runClient_setDist_bind,
            spec_runClient_setPred_bind, spec_runClient_decreaseKey]
        have hq : (IndexedMinPQ.dom (syncQ S (Function.update dm v (some (du + c))))).card =
            (IndexedMinPQ.dom (syncQ S dm)).card := by
          rw [← syncQ_update hvS, IndexedMinPQ.dom_decreaseKey]
          exact IndexedMinPQ.mem_dom_iff.mpr ⟨dv, by simp [syncQ, hvS, hdm]⟩
        rw [syncQ_update hvS] at hrun
        have hst : tdnRelaxStep travelTime depart u du v (dm, pm) =
            (Function.update dm v (some (du + c)), Function.update pm v (some u.val)) := by
          simp [tdnRelaxStep, ht, hdm, hlt]
        rw [hst]
        refine TDNRuns.of_runClient rate hrun ?_ ?_
        · have hpm_v : (Dictionary.dom pm).card < n ∨ (pm v).isSome := by
            rcases hpm : pm v with _ | _ <;>
              [exact Or.inl (dict_card_dom_lt hpm); exact Or.inr rfl]
          simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, Dictionary.valid,
            IndexedMinPQ.valid, hi, hvb, hdm, hV, hK, syncQ, hvS, hlt.le, u.isLt, hpm_v]
        · simp only [opWeight_cons rate, opWeight_nil rate, tdnPot, hq,
            unreachedCount_update_of_some hdm, predKind, tdnEdgeRate]
          omega
      · have hrun : (predSpec n K V).runClient ((syncQ S dm, dm, adj), pm)
            (tdnRelaxEdge travelTime depart u du i) =
            ((), ((syncQ S dm, dm, adj), pm),
              [.inl (.inr (.inr (.edge u i))), .inl (.inr (.inl (.query v)))]) := by
          simp only [tdnRelaxEdge, spec_runClient_edge_bind, AdjacencyList.step_edge _ _ hi, hvb,
            ht, spec_runClient_getDist_bind, hdm, hlt, ite_false]
          rfl
        have hst : tdnRelaxStep travelTime depart u du v (dm, pm) = (dm, pm) := by
          simp [tdnRelaxStep, ht, hdm, hlt]
        rw [hst]
        refine TDNRuns.of_runClient rate hrun ?_ ?_
        · simp [StateTransitionSpec.validHistory_cons, AdjacencyList.valid, hi]
        · simp only [opWeight_cons rate, opWeight_nil rate, predKind, tdnEdgeRate]
          omega

/-- Relaxing outgoing edges from `(u, du)` leaves any vertex whose current distance cannot improve
unchanged. -/
theorem tdnScanMap_of_le (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (u : Fin n) (du : ℕ) {dm : Dictionary.State n} {v : Fin n} {dv : ℕ} (es : List (Fin n × ℕ))
    (hv : dm v = some dv)
    (hle : ∀ c, travelTime u v (depart + du) = some c → dv ≤ du + c) :
    tdnScanMap travelTime depart u du es dm v = some dv := by
  induction es generalizing dm with
  | nil => exact hv
  | cons e es ih =>
    obtain ⟨w, _⟩ := e
    refine ih ?_
    dsimp only
    by_cases hw : v = w
    · subst hw; rw [Function.update_self]; unfold tdnRelaxOpt
      cases ht : travelTime u v (depart + du) with
      | none => exact hv
      | some c => simp only [hv, relaxOpt, min_eq_right (hle c ht)]
    · rw [Function.update_of_ne hw, hv]

private theorem forM_tdnRelaxEdge_runs (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (S : Finset (Fin n)) (dm pm : Dictionary.State n) (adj : AdjacencyList.State n)
    (u : Fin n) (du : ℕ)
    (hset : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      v ∈ S → ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      du + c ≤ K ∧ du + c < V) {k : ℕ} (hk : k ≤ (adj u).length) :
    let st' := tdnScanPredMap travelTime depart u du ((adj u).take k) (dm, pm)
    TDNRuns rate pU pQ ((syncQ S dm, dm, adj), pm)
      ((List.range k).forM (tdnRelaxEdge (K := K) (V := V) travelTime depart u du))
      ((syncQ S st'.1, st'.1, adj), st'.2)
      (k * tdnEdgeRate rate pU pQ) := by
  induction k with
  | zero => simpa [tdnScanPredMap] using TDNRuns.pure rate ((syncQ S dm, dm, adj), pm)
  | succ k ih =>
    have hk' : k < (adj u).length := hk
    rcases hvb : (adj u)[k] with ⟨v, b⟩
    have hmem : (v, b) ∈ adj u := hvb ▸ List.getElem_mem hk'
    have htake : (adj u).take (k + 1) = (adj u).take k ++ [(v, b)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', hvb]
      rfl
    have hS : ∀ c, travelTime u v (depart + du) = some c → v ∈ S →
        ∃ dv, (tdnScanPredMap travelTime depart u du ((adj u).take k) (dm, pm)).1 v = some dv ∧
          dv ≤ du + c := by
      intro c ht hvS
      rw [tdnScanPredMap_fst]
      obtain ⟨dv, hdv, hle⟩ := hset v b c hmem ht hvS
      refine ⟨dv, tdnScanMap_of_le travelTime depart u du _ hdv fun c' ht' => ?_, hle⟩
      have : c' = c := Option.some.inj (ht'.symm.trans ht)
      subst this; exact hle
    have hedge := tdnRelaxEdge_runs rate travelTime depart S
      (tdnScanPredMap travelTime depart u du ((adj u).take k) (dm, pm)).1
      (tdnScanPredMap travelTime depart u du ((adj u).take k) (dm, pm)).2
      adj hk' hvb hS (fun c ht => hbound v b c hmem ht) (pU := pU) (pQ := pQ)
    rw [List.range_succ]
    change TDNRuns rate pU pQ _ (forM (List.range k ++ [k]) (tdnRelaxEdge travelTime depart u du))
      _ _
    rw [List.forM_append, List.forM_cons, List.forM_nil, htake, tdnScanPredMap_append_singleton]
    exact ((ih hk'.le).bind rate (hedge.bind rate (TDNRuns.pure rate _))).mono rate
      (Nat.le_of_eq (by ring))

/-- Amortized `TDNRuns` bound for scanning all outgoing arcs of `(u, du)`. -/
theorem tdnScan_runs (travelTime : Fin n → Fin n → ℕ → Option ℕ) (depart : ℕ)
    (S : Finset (Fin n)) (dm pm : Dictionary.State n) (adj : AdjacencyList.State n)
    (u : Fin n) (du : ℕ)
    (hset : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      v ∈ S → ∃ dv, dm v = some dv ∧ dv ≤ du + c)
    (hbound : ∀ v b c, (v, b) ∈ adj u → travelTime u v (depart + du) = some c →
      du + c ≤ K ∧ du + c < V) :
    let st' := tdnScanPredMap travelTime depart u du (adj u) (dm, pm)
    TDNRuns rate pU pQ ((syncQ S dm, dm, adj), pm)
      (tdnScan (K := K) (V := V) travelTime depart u du)
      ((syncQ S st'.1, st'.1, adj), st'.2)
      (rate .graph + (adj u).length * tdnEdgeRate rate pU pQ) := by
  have h := forM_tdnRelaxEdge_runs rate travelTime depart S dm pm adj u du hset hbound
    (pU := pU) (pQ := pQ) (k := (adj u).length) le_rfl
  rw [List.take_length] at h
  exact TDNRuns.lift_bind_of_eq rate (.inl (.inr (.inr (.degree u)))) trivial rfl h

/-- Tentative distance map `Fin n → WithTop ℕ` induced by a `Dictionary.State n`. -/
@[expose] def tentativeDist (dm : Dictionary.State n) (v : Fin n) : WithTop ℕ :=
  (dm v).elim ⊤ (↑)

/-- Unreached vertices have tentative distance `⊤`. -/
theorem tentativeDist_of_none {dm : Dictionary.State n} {v : Fin n} (h : dm v = none) :
    tentativeDist dm v = ⊤ := by simp only [tentativeDist, h, Option.elim_none]

/-- Reached vertices have finite tentative distance `(d : WithTop ℕ)`. -/
theorem tentativeDist_of_some {dm : Dictionary.State n} {v : Fin n} {d : ℕ} (h : dm v = some d) :
    tentativeDist dm v = (d : WithTop ℕ) := by simp only [tentativeDist, h, Option.elim_some]

private theorem tentativeDist_tdnScanMap_le (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n)
    (v : Fin n) :
    tentativeDist (tdnScanMap travelTime depart u du es dm) v ≤ tentativeDist dm v := by
  induction es generalizing dm with
  | nil => exact le_rfl
  | cons e es ih =>
    obtain ⟨w, _⟩ := e
    refine (ih _).trans ?_
    by_cases hw : v = w
    · subst hw; simp only [tentativeDist, Function.update_self, tdnRelaxOpt]
      cases travelTime u v (depart + du) with
      | none => exact le_rfl
      | some c =>
        cases dm v with
        | none => exact le_top
        | some d => exact WithTop.coe_le_coe.mpr (min_le_right _ _)
    · simp only [tentativeDist, Function.update_of_ne hw]; exact le_rfl

private theorem tentativeDist_tdnScanMap_of_mem (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ)) (dm : Dictionary.State n)
    {v : Fin n} {b c : ℕ} (hmem : (v, b) ∈ es) (ht : travelTime u v (depart + du) = some c) :
    tentativeDist (tdnScanMap travelTime depart u du es dm) v ≤ ((du + c : ℕ) : WithTop ℕ) := by
  induction es generalizing dm with
  | nil => cases hmem
  | cons e es ih =>
    obtain ⟨w, _⟩ := e
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      refine (tentativeDist_tdnScanMap_le travelTime depart u du es _ v).trans ?_
      simp only [tentativeDist, Function.update_self, tdnRelaxOpt, ht, relaxOpt]
      cases dm v with
      | none => exact le_rfl
      | some d => exact WithTop.coe_le_coe.mpr (min_le_left _ _)
    · exact ih _ hmem'

private theorem tdnScanPredMap_spec (travelTime : Fin n → Fin n → ℕ → Option ℕ)
    (depart : ℕ) (u : Fin n) (du : ℕ) (es : List (Fin n × ℕ))
    (dm pm : Dictionary.State n) (v : Fin n) :
    let res := tdnScanPredMap travelTime depart u du es (dm, pm)
    (res.1 v = dm v ∧ res.2 v = pm v) ∨
      ∃ b c, (v, b) ∈ es ∧ travelTime u v (depart + du) = some c ∧
        res.1 v = some (du + c) ∧ res.2 v = some u.val ∧
        ∀ d₀, dm v = some d₀ → du + c < d₀ := by
  induction es generalizing dm pm with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨w, b⟩ := e
    rcases eq_or_ne v w with rfl | hvw
    · have hstep :
          (tdnRelaxStep travelTime depart u du v (dm, pm) = (dm, pm) ∧
            ∀ c, travelTime u v (depart + du) = some c →
              ∃ d₀, dm v = some d₀ ∧ d₀ ≤ du + c) ∨
          (∃ c, travelTime u v (depart + du) = some c ∧
            tdnRelaxStep travelTime depart u du v (dm, pm) =
              (Function.update dm v (some (du + c)), Function.update pm v (some u.val)) ∧
            ∀ d₀, dm v = some d₀ → du + c < d₀) := by
        cases ht : travelTime u v (depart + du) with
        | none => exact Or.inl ⟨by simp [tdnRelaxStep, ht], fun c hc => by simp at hc⟩
        | some c =>
          cases hdm : dm v with
          | none =>
            exact Or.inr ⟨c, rfl, by simp [tdnRelaxStep, ht, hdm], fun d₀ hd₀ => by simp at hd₀⟩
          | some dv =>
            by_cases hlt : du + c < dv
            · exact Or.inr ⟨c, rfl, by simp [tdnRelaxStep, ht, hdm, hlt], fun d₀ hd₀ => by
                rw [← Option.some.inj hd₀]; exact hlt⟩
            · exact Or.inl ⟨by simp [tdnRelaxStep, ht, hdm, hlt], fun c' hc' => ⟨dv, rfl, by
                rw [← Option.some.inj hc']; exact Nat.le_of_not_lt hlt⟩⟩
      rcases hstep with ⟨heq, hle⟩ | ⟨c, ht, heq, hlt⟩
      · simp only [tdnScanPredMap, List.foldl_cons, heq]
        rcases ih dm pm with h1 | ⟨b', c', hmem', ht', h1', h2', hlt'⟩
        · exact Or.inl h1
        · exact Or.inr ⟨b', c', List.mem_cons_of_mem _ hmem', ht', h1', h2', hlt'⟩
      · simp only [tdnScanPredMap, List.foldl_cons, heq]
        rcases ih (Function.update dm v (some (du + c)))
            (Function.update pm v (some u.val)) with
          ⟨h1, h2⟩ | ⟨b', c', hmem', ht', h1', h2', hlt'⟩
        · rw [Function.update_self] at h1 h2
          exact Or.inr ⟨b, c, List.mem_cons_self, ht, h1, h2, hlt⟩
        · refine Or.inr ⟨b', c', List.mem_cons_of_mem _ hmem', ht', h1', h2', fun d₀ hd₀ => ?_⟩
          have h1 := hlt' (du + c) (Function.update_self _ _ _)
          have h2 := hlt d₀ hd₀
          omega
    · have h12 : (tdnRelaxStep travelTime depart u du w (dm, pm)).1 v = dm v ∧
          (tdnRelaxStep travelTime depart u du w (dm, pm)).2 v = pm v := by
        cases htw : travelTime u w (depart + du) with
        | none => simp [tdnRelaxStep, htw]
        | some c =>
          cases hdmw : dm w with
          | none => simp [tdnRelaxStep, htw, hdmw, Function.update_of_ne hvw]
          | some dv =>
            simp only [tdnRelaxStep, htw, hdmw]; split_ifs <;> simp [Function.update_of_ne hvw]
      simp only [tdnScanPredMap, List.foldl_cons]
      rcases ih (tdnRelaxStep travelTime depart u du w (dm, pm)).1
          (tdnRelaxStep travelTime depart u du w (dm, pm)).2 with
        ⟨ha, hb⟩ | ⟨b', c', hmem', ht', ha, hb, hlt'⟩
      · rw [h12.1] at ha; rw [h12.2] at hb; exact Or.inl ⟨ha, hb⟩
      · rw [h12.1] at hlt'
        exact Or.inr ⟨b', c', List.mem_cons_of_mem _ hmem', ht', ha, hb, hlt'⟩

/-- Running loop invariant on `(dm, pm)` for consistent TDN Dijkstra clients. -/
structure GoodTDN (T : TDNListInstance) (Wmax : ℕ) (S : Finset (Fin T.n))
    (dm pm : Dictionary.State T.n) : Prop where
  /-- Origin `T.start` has tentative cost `0`. -/
  source_zero : dm T.start = some 0
  /-- Origin `T.start` has no predecessor. -/
  source_parent : pm T.start = none
  /-- Every settled vertex is reached. -/
  reached : ∀ v ∈ S, dm v ≠ none
  /-- Every settled vertex has cost at most every unsettled vertex. -/
  settled_le_unsettled : ∀ w ∈ S, ∀ v ∉ S, tentativeDist dm w ≤ tentativeDist dm v
  /-- Every settled vertex achieves the global minimum arrival time from `T.start`. -/
  lower_bound : ∀ v ∈ S, ∀ q : ArrowWalk T.toTDN.graph.AdjHom T.start v,
    (T.depart : WithTop ℕ) + tentativeDist dm v ≤ tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ)
  /-- Every outgoing arc from a settled vertex has been relaxed. -/
  relaxed : ∀ w ∈ S, ∀ dw, dm w = some dw → ∀ v, T.toTDN.graph.Adj w v →
    tentativeDist dm v ≤ (dw : WithTop ℕ) + T.toTDN.travelTime w v (T.depart + dw)
  /-- Acyclic predecessor tree ranked by settlement order, witnessing every finite non-start
  cost. -/
  parent_spec : ∃ rank : Fin T.n → ℕ,
    (∀ w ∈ S, rank w < S.card) ∧
    (∀ v dv, v ≠ T.start → dm v = some dv →
      ∃ (u : Fin T.n) (du b c : ℕ),
        pm v = some u.val ∧ u ∈ S ∧ (v, b) ∈ T.adj u ∧
        dm u = some du ∧ T.travelTime u v (T.depart + du) = some c ∧
        dv = du + c ∧ (v ∈ S → rank u < rank v))
  /-- Every finite tentative cost is bounded by `S.card * Wmax`. -/
  bound : ∀ v d, dm v = some d → d ≤ S.card * Wmax

/-- Lift `(S, dm, pm)` to a `DijkstraState (Fin T.n) ℕ`. -/
@[expose] def GoodTDN.toDijkstraState {T : TDNListInstance} (S : Finset (Fin T.n))
    (dm pm : Dictionary.State T.n) : DijkstraState (Fin T.n) ℕ where
  settled := S
  cost := tentativeDist dm
  parent := predMap pm
  done := false
  steps := 0

/-- `GoodTDN` implies `TDNInv` on `T.toTDN` with `predMap pm`. -/
theorem GoodTDN.toTDNInv {T : TDNListInstance} {Wmax : ℕ} {S : Finset (Fin T.n)}
    {dm pm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm pm) :
    TDNInv T.toTDN T.start T.depart (GoodTDN.toDijkstraState S dm pm) where
  source_cost := tentativeDist_of_some h.source_zero
  source_parent := by simp [GoodTDN.toDijkstraState, predMap, h.source_parent]
  settled_le_unsettled := h.settled_le_unsettled
  settled_finite := fun u hu => by
    obtain ⟨du, hdu⟩ := Option.ne_none_iff_exists'.mp (h.reached u hu)
    simp [GoodTDN.toDijkstraState, tentativeDist_of_some hdu]
  lower_bound := fun v q hv => h.lower_bound v hv q
  relaxed := fun u hu du hcu v' hadj => by
    have hdu : dm u = some du := by
      cases hdm : dm u with
      | none => simp [GoodTDN.toDijkstraState, tentativeDist_of_none hdm] at hcu
      | some x =>
        simp only [GoodTDN.toDijkstraState, tentativeDist_of_some hdm] at hcu
        cases hcu
        rfl
    exact h.relaxed u hu du hdu v' hadj
  parent_spec := by
    obtain ⟨rank, hrb, hps⟩ := h.parent_spec
    refine ⟨rank, hrb, fun v hvt hfin => ?_⟩
    cases hdm : dm v with
    | none => simp [GoodTDN.toDijkstraState, tentativeDist_of_none hdm] at hfin
    | some dv =>
      obtain ⟨u, du, b, c, hpm, huS, hmem, hdu, ht, hdv, hr⟩ := hps v dv hvt hdm
      refine ⟨u, du, ?_, huS, ⟨b, hmem⟩, tentativeDist_of_some hdu, ?_, hr⟩
      · simp [GoodTDN.toDijkstraState, predMap, hpm, u.isLt]
      · simp only [GoodTDN.toDijkstraState, tentativeDist_of_some hdm, ht, Option.elim_some, hdv]
        exact Nat.cast_add du c

/-- Reconstruct a simple path from `T.start` to any vertex `v` with `dm v = some dv` via `pm`. -/
theorem GoodTDN.reconstruct {T : TDNListInstance} {Wmax : ℕ} {S : Finset (Fin T.n)}
    {dm pm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm pm)
    {v : Fin T.n} {dv : ℕ} (hdv : dm v = some dv) :
    ∃ q : ArrowWalk T.toTDN.graph.AdjHom T.start v,
      reconstructWalk T.toTDN.graph (predMap pm) T.start T.n v = some q ∧
      q.IsPath ∧
      (∀ w ∈ q.vertices, w = v ∨ w ∈ S) ∧
      tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ((T.depart + dv : ℕ) : WithTop ℕ) := by
  have hfin : (GoodTDN.toDijkstraState S dm pm).cost v ≠ ⊤ := by
    simp [GoodTDN.toDijkstraState, tentativeDist_of_some hdv]
  obtain ⟨q, hrec, hpath, hverts, harr⟩ := h.toTDNInv.reconstruct_finite hfin
  rw [Fintype.card_fin] at hrec
  refine ⟨q, hrec, hpath, hverts, ?_⟩
  simpa [GoodTDN.toDijkstraState, tentativeDist_of_some hdv] using harr

/-- Reconstruct a simple path with explicit fuel `fuel ≥ S.card + 1` to any reached vertex `v`
with `dm v = some dv`, using any predecessor map `pm'` agreeing with `pm` on `S` and at `v`. -/
theorem GoodTDN.reconstruct_of_fuel_congr {T : TDNListInstance} {Wmax : ℕ} {S : Finset (Fin T.n)}
    {dm pm pm' : Dictionary.State T.n} (h : GoodTDN T Wmax S dm pm)
    {fuel : ℕ} (hfuel : S.card ≤ fuel) {v : Fin T.n} {dv : ℕ} (hdv : dm v = some dv)
    (hagree : ∀ w ∈ S, predMap pm' w = predMap pm w) (hvp : predMap pm' v = predMap pm v) :
    ∃ q : ArrowWalk T.toTDN.graph.AdjHom T.start v,
      reconstructWalk T.toTDN.graph (predMap pm') T.start (fuel + 1) v = some q ∧
      q.IsPath ∧
      (∀ w ∈ q.vertices, w = v ∨ w ∈ S) ∧
      tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ((T.depart + dv : ℕ) : WithTop ℕ) := by
  obtain ⟨rank, hrb, hps⟩ := h.parent_spec
  by_cases hvt : v = T.start
  · subst hvt
    have hdv0 : dv = 0 := Option.some.inj (hdv.symm.trans h.source_zero)
    subst hdv0
    refine ⟨ArrowWalk.nil T.start, reconstructWalk_self _ _ T.start (fuel + 1),
      ArrowWalk.isPath_nil T.start, fun w hw => Or.inl (by simpa using hw), ?_⟩
    rw [tdnArrivalTime_nil, add_zero]
  · obtain ⟨u, du, b, c, hpm, huS, hmem, hdu, ht, rfl, hr⟩ := hps v dv hvt hdv
    have hinv := h.toTDNInv
    have hrank : ∀ w, w ≠ T.start → (GoodTDN.toDijkstraState S dm pm).cost w ≠ ⊤ →
        ∃ (u₀ : Fin T.n) (du₀ : ℕ),
          (GoodTDN.toDijkstraState S dm pm).parent w = some u₀ ∧ u₀ ∈ S ∧
            T.toTDN.graph.Adj u₀ w ∧
            (GoodTDN.toDijkstraState S dm pm).cost u₀ = (du₀ : WithTop ℕ) ∧
            (GoodTDN.toDijkstraState S dm pm).cost w =
              (du₀ : WithTop ℕ) + T.toTDN.travelTime u₀ w (T.depart + du₀) ∧
            (w ∈ S → rank u₀ < rank w) := by
      intro w hwt hwfin
      cases hdmw : dm w with
      | none => simp [GoodTDN.toDijkstraState, tentativeDist_of_none hdmw] at hwfin
      | some dw =>
        obtain ⟨u₀, du₀, b₀, c₀, hpm₀, hu₀S, hmem₀, hdu₀, ht₀, hdw, hr₀⟩ := hps w dw hwt hdmw
        refine ⟨u₀, du₀, ?_, hu₀S, ⟨b₀, hmem₀⟩, tentativeDist_of_some hdu₀, ?_, hr₀⟩
        · simp [GoodTDN.toDijkstraState, predMap, hpm₀, u₀.isLt]
        · simp only [GoodTDN.toDijkstraState, tentativeDist_of_some hdmw, ht₀, Option.elim_some,
            hdw]
          exact Nat.cast_add du₀ c₀
    obtain ⟨q₀, hrec₀, hpath₀, hverts₀, harr₀⟩ :=
      reconstructWalk_of_settled hinv hrank fuel u huS (lt_of_lt_of_le (hrb u huS) hfuel)
    have hclosed : ∀ w ∈ S, w ≠ T.start → ∀ u₀,
        predMap pm w = some u₀ → u₀ ∈ S ∧ rank u₀ < rank w := by
      intro w hwS hwt u₀ hpu₀
      obtain ⟨dw, hdmw⟩ := Option.ne_none_iff_exists'.mp (h.reached w hwS)
      obtain ⟨u₁, du₁, b₁, c₁, hpm₁, hu₁S, _, _, _, _, hr₁⟩ := hps w dw hwt hdmw
      have hpu₁ : predMap pm w = some u₁ := by simp [predMap, hpm₁, u₁.isLt]
      obtain rfl : u₀ = u₁ := Option.some.inj (hpu₀.symm.trans hpu₁)
      exact ⟨hu₁S, hr₁ hwS⟩
    have hcongr := reconstructWalk_of_settled_parent_congr (G' := T.toTDN.graph) (t := T.start)
      (S := S) (p₁ := predMap pm) (p₂ := predMap pm') (rank := rank)
      (fun w hw => (hagree w hw).symm) hclosed fuel u huS (lt_of_lt_of_le (hrb u huS) hfuel)
    have hrec₀' : reconstructWalk T.toTDN.graph (predMap pm') T.start fuel u = some q₀ :=
      hcongr.symm.trans (by simpa [GoodTDN.toDijkstraState] using hrec₀)
    have hpu : predMap pm' v = some u := hvp.trans (by simp [predMap, hpm, u.isLt])
    have hadj : T.toTDN.graph.Adj u v := ⟨b, hmem⟩
    refine ⟨q₀.cons ⟨hadj⟩, ?_, ?_, ?_, ?_⟩
    · rw [reconstructWalk_succ_of_ne T.toTDN.graph (predMap pm') T.start fuel hvt hpu hadj,
        hrec₀']
      rfl
    · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
      refine ⟨(ArrowWalk.isPath_def _).mp hpath₀, List.nodup_singleton v, ?_⟩
      intro w hw v' hv' heq
      rw [List.mem_singleton] at hv'
      subst hv'; subst heq
      by_cases hvs : w ∈ S
      · have hru_lt := hr hvs
        have hw_le := (hverts₀ w hw).2
        omega
      · exact hvs (hverts₀ w hw).1
    · intro w hw
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inr (hverts₀ w hw).1
      · exact Or.inl rfl
    · rw [tdnArrivalTime_cons]
      erw [harr₀]
      simp only [GoodTDN.toDijkstraState, tentativeDist_of_some hdu]
      change extArcStep T.toTDN.travelTime u v
          ((T.depart : WithTop ℕ) + (du : WithTop ℕ)) = ((T.depart + (du + c) : ℕ) : WithTop ℕ)
      have hcoe : ((T.depart + du : ℕ) : WithTop ℕ) = WithTop.some (T.depart + du) := rfl
      have htrav : T.toTDN.travelTime u v (T.depart + du) = (c : WithTop ℕ) := by simp [ht]
      rw [← Nat.cast_add, hcoe, extArcStep_coe, htrav, ← hcoe, ← Nat.cast_add, add_assoc]

/-- Reconstruct a simple path with explicit fuel `fuel + 1` whenever `S.card ≤ fuel` to any reached
vertex `v` with `dm v = some dv`. -/
theorem GoodTDN.reconstruct_of_fuel {T : TDNListInstance} {Wmax : ℕ} {S : Finset (Fin T.n)}
    {dm pm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm pm)
    {fuel : ℕ} (hfuel : S.card ≤ fuel) {v : Fin T.n} {dv : ℕ} (hdv : dm v = some dv) :
    ∃ q : ArrowWalk T.toTDN.graph.AdjHom T.start v,
      reconstructWalk T.toTDN.graph (predMap pm) T.start (fuel + 1) v = some q ∧
      q.IsPath ∧
      (∀ w ∈ q.vertices, w = v ∨ w ∈ S) ∧
      tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) = ((T.depart + dv : ℕ) : WithTop ℕ) :=
  h.reconstruct_of_fuel_congr hfuel hdv (fun _ _ => rfl) rfl

/-- Cut lemma for `GoodTDN` on consistent TDNs. -/
theorem GoodTDN.cut {T : TDNListInstance} {Wmax : ℕ} {S : Finset (Fin T.n)}
    {dm pm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm pm)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    {v : Fin T.n} (q : ArrowWalk T.toTDN.graph.AdjHom T.start v) (hv : v ∉ S) :
    ∃ x, x ∉ S ∧
      (T.depart : WithTop ℕ) + tentativeDist dm x ≤
        tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) := by
  induction q with
  | nil =>
    refine ⟨T.start, hv, ?_⟩
    change (T.depart : WithTop ℕ) + tentativeDist dm T.start ≤
      tdnArrivalTime T.toTDN (ArrowWalk.nil T.start) (T.depart : WithTop ℕ)
    rw [tentativeDist_of_some h.source_zero, tdnArrivalTime_nil]
    change ((T.depart + 0 : ℕ) : WithTop ℕ) ≤ _
    rw [add_zero]
  | @cons u w q e ih =>
    change ∃ x, x ∉ S ∧
      (T.depart : WithTop ℕ) + tentativeDist dm x ≤
        tdnArrivalTime T.toTDN (ArrowWalk.cons q e) (T.depart : WithTop ℕ)
    rw [tdnArrivalTime_cons]
    by_cases hu : u ∈ S
    · obtain ⟨du, hdu⟩ := Option.ne_none_iff_exists'.mp (h.reached u hu)
      have hrel := h.relaxed u hu du hdu w e.down
      have hlb := h.lower_bound u hu q
      rw [tentativeDist_of_some hdu] at hlb
      have hstep := (isConsistentExtFee_iff_monotone.mp hcons e.down) hlb
      refine ⟨w, hv, ?_⟩
      exact ((withTop_add_le_add_iff_left T.depart _ _).mpr hrel).trans
        ((withTop_add_arcStep T.toTDN.travelTime u w T.depart du).le.trans hstep)
    · obtain ⟨x, hx, hxq⟩ := ih hu
      refine ⟨x, hx, hxq.trans ?_⟩
      have hmono := le_tdnArrivalTime T.toTDN ((ArrowWalk.nil u).cons e)
        (tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ))
      simpa only [tdnArrivalTime_cons, tdnArrivalTime_nil] using hmono

/-- Optimality of a minimum-cost unsettled vertex under `GoodTDN`. -/
theorem GoodTDN.min_unsettled_optimal {T : TDNListInstance} {Wmax : ℕ}
    {S : Finset (Fin T.n)} {dm pm : Dictionary.State T.n} (h : GoodTDN T Wmax S dm pm)
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    {u : Fin T.n} (hu : u ∉ S) (hmin : ∀ v ∉ S, tentativeDist dm u ≤ tentativeDist dm v)
    (q : ArrowWalk T.toTDN.graph.AdjHom T.start u) :
    (T.depart : WithTop ℕ) + tentativeDist dm u ≤
      tdnArrivalTime T.toTDN q (T.depart : WithTop ℕ) := by
  obtain ⟨x, hx, hxq⟩ := h.cut hcons q hu
  exact ((withTop_add_le_add_iff_left T.depart _ _).mpr (hmin x hx)).trans hxq

/-- Preservation of `GoodTDN` when visiting the minimum-key vertex `(u, du)` from `syncQ S dm`. -/
theorem GoodTDN.visit {T : TDNListInstance} {Wmax : ℕ}
    (hcons : IsConsistentExtFee T.toTDN.graph T.toTDN.travelTime)
    (hW : ∀ u v b x c, (v, b) ∈ T.adj u → T.travelTime u v x = some c → c ≤ Wmax)
    (hK : T.n * Wmax ≤ K) (hV : T.n * Wmax < V)
    {S : Finset (Fin T.n)} {dm pm : Dictionary.State T.n} (hgood : GoodTDN T Wmax S dm pm)
    {u : Fin T.n} {du : ℕ} (hf : IndexedMinPQ.findMin (syncQ S dm) = some (u, du)) :
    let st' := tdnScanPredMap T.travelTime T.depart u du (T.adj u) (dm, pm)
    u ∉ S ∧ dm u = some du ∧
      (∀ v ∉ S, tentativeDist dm u ≤ tentativeDist dm v) ∧
      (∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
        v ∈ insert u S → ∃ dv, dm v = some dv ∧ dv ≤ du + c) ∧
      (∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
        du + c ≤ K ∧ du + c < V) ∧
      GoodTDN T Wmax (insert u S) st'.1 st'.2 := by
  have hqu := IndexedMinPQ.findMin_eq_some_state hf
  have huS : u ∉ S := fun h => by simp [syncQ, h] at hqu
  have hdu : dm u = some du := by simpa [syncQ, huS] using hqu
  have hDu : tentativeDist dm u = (du : WithTop ℕ) := tentativeDist_of_some hdu
  have hmin : ∀ v ∉ S, tentativeDist dm u ≤ tentativeDist dm v := by
    intro v hv
    rcases hdv : dm v with _ | dv
    · exact tentativeDist_of_none hdv ▸ le_top
    · rw [tentativeDist_of_some hdv, hDu]
      exact WithTop.coe_le_coe.mpr
        (IndexedMinPQ.findMin_key_le hf (v := v) (k' := dv) (by simp [syncQ, hv, hdv]))
  have hset : ∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
      v ∈ insert u S → ∃ dv, dm v = some dv ∧ dv ≤ du + c := by
    intro v _ c _ _ hv
    rcases Finset.mem_insert.mp hv with hvu | hvS
    · rw [hvu]; exact ⟨du, hdu, Nat.le_add_right du c⟩
    · obtain ⟨dv, hdv⟩ := Option.ne_none_iff_exists'.mp (hgood.reached v hvS)
      have hle := hgood.settled_le_unsettled v hvS u huS
      rw [tentativeDist_of_some hdv, hDu, Nat.cast_le] at hle
      exact ⟨dv, hdv, hle.trans (Nat.le_add_right du c)⟩
  have hcard : S.card + 1 ≤ T.n := by
    simpa [Finset.card_insert_of_notMem huS] using Finset.card_le_univ (insert u S)
  have hduW : du ≤ S.card * Wmax := hgood.bound u du hdu
  have hbound : ∀ v b c, (v, b) ∈ T.adj u → T.travelTime u v (T.depart + du) = some c →
      du + c ≤ K ∧ du + c < V := by
    intro v b c hmem ht
    have hc : c ≤ Wmax := hW u v b (T.depart + du) c hmem ht
    have hle : du + c ≤ T.n * Wmax := by
      have : (S.card + 1) * Wmax ≤ T.n * Wmax := Nat.mul_le_mul_right Wmax hcard
      nlinarith
    omega
  set st' := tdnScanPredMap T.travelTime T.depart u du (T.adj u) (dm, pm)
  have hdm'_eq : st'.1 = tdnScanMap T.travelTime T.depart u du (T.adj u) dm :=
    tdnScanPredMap_fst T.travelTime T.depart u du (T.adj u) dm pm
  have hsettled_eq : ∀ w ∈ insert u S, st'.1 w = dm w := by
    intro w hw
    rw [hdm'_eq]
    rcases Finset.mem_insert.mp hw with hwu | hwS
    · rw [hwu]
      exact (tdnScanMap_of_le _ _ _ _ _ hdu fun c _ => Nat.le_add_right du c).trans hdu.symm
    · obtain ⟨dw, hdw⟩ := Option.ne_none_iff_exists'.mp (hgood.reached w hwS)
      have hle := hgood.settled_le_unsettled w hwS u huS
      rw [tentativeDist_of_some hdw, hDu, Nat.cast_le] at hle
      exact (tdnScanMap_of_le _ _ _ _ _ hdw fun c _ =>
        hle.trans (Nat.le_add_right du c)).trans hdw.symm
  refine ⟨huS, hdu, hmin, hset, hbound, ?_⟩
  refine
    { source_zero := by
        rw [hdm'_eq]
        exact tdnScanMap_of_le _ _ _ _ _ hgood.source_zero fun c _ => Nat.zero_le _
      source_parent := by
        rcases tdnScanPredMap_spec T.travelTime T.depart u du (T.adj u) dm pm T.start with
          ⟨_, h2⟩ | ⟨_, _, _, _, _, _, hlt⟩
        · exact h2.trans hgood.source_parent
        · have := hlt 0 hgood.source_zero; omega
      reached := fun v hv => by
        rw [hsettled_eq v hv]
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · rw [hvu]; simp [hdu]
        · exact hgood.reached v hvS
      settled_le_unsettled := fun w hw v hv => by
        have hw_le_u : tentativeDist dm w ≤ tentativeDist dm u := by
          rcases Finset.mem_insert.mp hw with hwu | hwS
          · rw [hwu]
          · exact hgood.settled_le_unsettled w hwS u huS
        have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
        change tentativeDist st'.1 w ≤ tentativeDist st'.1 v
        rw [tentativeDist, hsettled_eq w hw]
        change tentativeDist dm w ≤ tentativeDist st'.1 v
        cases hdv' : st'.1 v with
        | none => rw [tentativeDist_of_none hdv']; exact le_top
        | some dv' =>
          rw [tentativeDist_of_some hdv']
          rcases tdnScanPredMap_spec T.travelTime T.depart u du (T.adj u) dm pm v with
            ⟨hold, _⟩ | ⟨_, c, _, _, h1, _, _⟩
          · rw [hold] at hdv'
            exact hw_le_u.trans (tentativeDist_of_some hdv' ▸ hmin v hvS)
          · rw [h1] at hdv'
            rw [Option.some.inj hdv'.symm]
            rw [hDu] at hw_le_u
            exact hw_le_u.trans (WithTop.coe_le_coe.mpr (Nat.le_add_right du c))
      lower_bound := fun v hv q => by
        rw [tentativeDist, hsettled_eq v hv]
        change (T.depart : WithTop ℕ) + tentativeDist dm v ≤ _
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · subst hvu; exact hgood.min_unsettled_optimal hcons huS hmin q
        · exact hgood.lower_bound v hvS q
      relaxed := fun w hw dw hdw v hadj => by
        rw [hsettled_eq w hw] at hdw
        rcases Finset.mem_insert.mp hw with hwu | hwS
        · subst hwu
          have hdw' : dw = du := Option.some.inj (hdw.symm.trans hdu)
          subst hdw'
          obtain ⟨b, hmem⟩ := hadj
          cases ht : T.travelTime w v (T.depart + dw) with
          | none =>
            have : T.toTDN.travelTime w v (T.depart + dw) = ⊤ := by simp [ht]
            rw [this, WithTop.add_top]; exact le_top
          | some c =>
            have htrav : T.toTDN.travelTime w v (T.depart + dw) = (c : WithTop ℕ) := by simp [ht]
            rw [htrav, ← Nat.cast_add, hdm'_eq]
            exact tentativeDist_tdnScanMap_of_mem _ _ _ _ _ _ hmem ht
        · rw [hdm'_eq]
          exact (tentativeDist_tdnScanMap_le _ _ _ _ _ _ v).trans
            (hgood.relaxed w hwS dw hdw v hadj)
      parent_spec := by
        obtain ⟨rank, hrb, hps⟩ := hgood.parent_spec
        let rank' : Fin T.n → ℕ := fun w => if w = u then S.card else rank w
        refine ⟨rank', fun w hw => ?_, fun v dv hvt hdv => ?_⟩
        · rw [Finset.card_insert_of_notMem huS]
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · simp [rank']
          · have hwu : w ≠ u := fun heq => huS (heq ▸ hwS)
            simp [rank', hwu, Nat.lt_succ_of_lt (hrb w hwS)]
        · rcases tdnScanPredMap_spec T.travelTime T.depart u du (T.adj u) dm pm v with
            ⟨h1, h2⟩ | ⟨b, c, hmem, ht, h1, h2, hlt⟩
          · rw [h1] at hdv
            obtain ⟨u₀, du₀, b₀, c₀, hpm₀, hu₀S, hmem₀, hdu₀, ht₀, hdv₀, hr₀⟩ := hps v dv hvt hdv
            have hu₀_ne : u₀ ≠ u := fun heq => huS (heq ▸ hu₀S)
            refine ⟨u₀, du₀, b₀, c₀, h2.trans hpm₀, Finset.mem_insert_of_mem hu₀S, hmem₀,
              (hsettled_eq u₀ (Finset.mem_insert_of_mem hu₀S)).trans hdu₀, ht₀, hdv₀, fun hv => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvS
            · simp [rank', hu₀_ne, hrb u₀ hu₀S]
            · have hvu : v ≠ u := fun heq => huS (heq ▸ hvS)
              simp [rank', hu₀_ne, hvu, hr₀ hvS]
          · rw [h1] at hdv
            have hdv_eq : dv = du + c := Option.some.inj hdv.symm
            refine ⟨u, du, b, c, h2, Finset.mem_insert_self u S, hmem,
              (hsettled_eq u (Finset.mem_insert_self u S)).trans hdu, ht, hdv_eq, fun hv => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvS
            · have := hlt du hdu; omega
            · obtain ⟨dv₀, hdv₀⟩ := Option.ne_none_iff_exists'.mp (hgood.reached v hvS)
              have hle := hgood.settled_le_unsettled v hvS u huS
              rw [tentativeDist_of_some hdv₀, hDu, Nat.cast_le] at hle
              have := hlt dv₀ hdv₀; omega
      bound := fun v d hd => by
        rw [Finset.card_insert_of_notMem huS]
        rcases tdnScanPredMap_spec T.travelTime T.depart u du (T.adj u) dm pm v with
          ⟨h1, _⟩ | ⟨b, c, hmem, ht, h1, _, _⟩
        · rw [h1] at hd
          have := hgood.bound v d hd
          nlinarith
        · rw [h1] at hd
          have hd_eq : d = du + c := Option.some.inj hd.symm
          have hc := hW u v b (T.depart + du) c hmem ht
          nlinarith }

/-- Initial `GoodTDN` state after inserting `T.start` at cost `0` with empty predecessor map. -/
theorem GoodTDN.init (T : TDNListInstance) (Wmax : ℕ) :
    GoodTDN T Wmax ∅ (Function.update (Dictionary.empty T.n) T.start (some 0))
      (Dictionary.empty T.n) where
  source_zero := by simp
  source_parent := rfl
  reached := fun _ hv => absurd hv (Finset.notMem_empty _)
  settled_le_unsettled := fun _ hw => absurd hw (Finset.notMem_empty _)
  lower_bound := fun _ hv => absurd hv (Finset.notMem_empty _)
  relaxed := fun _ hw => absurd hw (Finset.notMem_empty _)
  parent_spec := ⟨fun _ => 0, fun _ hw => absurd hw (Finset.notMem_empty _),
    fun v dv hvt hdv => by simp [Function.update_of_ne hvt, Dictionary.empty] at hdv⟩
  bound := fun v d hd => by
    by_cases hv : v = T.start
    · rw [hv] at hd
      have hd0 : d = 0 := Option.some.inj (by simpa using hd.symm)
      omega
    · simp [Function.update_of_ne hv, Dictionary.empty] at hd

end ComplexityCore

attribute [nolint defsWithUnderscore] predSpec instDecidableEqPredOpKind instReprPredOpKind
  instReprPredOpKind.repr predKind predCharge predRateBound predBudget predMaxCount predMap pQueue
  pGetDist pSetDist pDegree pEdge pSetPred TDNListInstance.n TDNListInstance.adj
  TDNListInstance.travelTime TDNListInstance.start TDNListInstance.goal TDNListInstance.depart
  TDNListInstance.m TDNListInstance.toListInstance TDNListInstance.toTDN TDNListInstance.init
  TDNListInstance.predInit TDNListInstance.HasGoalDist LNListInstance.n LNListInstance.adj
  LNListInstance.fee LNListInstance.balance LNListInstance.start LNListInstance.goal
  LNListInstance.depart LNListInstance.m LNListInstance.toBarrierTDN
  LNListInstance.maxFeasibleFee tdnRelaxEdge tdnScan opWeight unreachedCount tdnPot TDNRuns
  tdnEdgeRate syncQ tdnScanMap tdnScanPredMap tentativeDist GoodTDN.toDijkstraState

end Papers.arxiv_2501_11419
