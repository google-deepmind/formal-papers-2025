module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lindermayr, Kirk Pruhs, Andréa W.
   Richa, Tegan Wilson, "Indirect Coflow Scheduling", arXiv:2511.12854,
   https://arxiv.org/abs/2511.12854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indirect Coflow Scheduling: Core Definitions

Core definitions and API for Section 2 ("Notation and Formal Definitions") of
Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, and Tegan Wilson,
*Indirect Coflow Scheduling* (`arXiv:2511.12854`, `main.tex` lines 654–728).

## Main definitions

- `TimePath n T`: directed paths from `(i, 0)` to `(j, t)` (`1 ≤ t ≤ T`) in the
  time-expanded network on `Fin n × {0, …, T}`.
- `StepMatching n` and `ConnectionSchedule n T`: physical bipartite matchings at each
  time step (without self-loops).
- `IsFeasibleRouting`, `IsDirect`, `IsIntegral`, `UsesSchedule`: feasibility,
  directness, integrality, and schedule support for indirect fractional routings.
- `totalDemand`, `totalCompletionTime`, `avgCompletionTime`, `maxRowColSum`,
  `uniformDemand`: objective functionals and demand matrix quantities.

## Main results

- `isIntegral_of_usesSchedule` and `exists_connectionSchedule_of_isIntegral`:
  equivalence between integral routings and routings supported on a connection schedule.
- `timePath_exists_first_physEdge` and `timePath_exists_last_physEdge`:
  every path between distinct nodes contains a first physical edge leaving its source
  and a last physical edge entering its destination.
- `sum_physEdgeFlow_eq_sum_physEdgeCount`: double-counting identity relating total
  physical-edge load to flow-weighted physical hop counts.
-/

public section

namespace Papers.arxiv_2511_12854

/-! ### Directed Paths in the Time-Expanded Network -/

/-- A directed path in the time-expanded network `Fin n × {0, …, T}` starting at time `0`
and arriving at time `completionTime = arrival.val + 1 ∈ {1, …, T}`. -/
structure TimePath (n T : ℕ) where
  /-- Zero-indexed arrival slot; the path finishes at time `arrival.val + 1`. -/
  arrival : Fin T
  /-- Sequence of network nodes visited at times `0, 1, …, arrival.val + 1`. -/
  nodes : Fin (arrival.val + 2) → Fin n

/-- Equivalence between `TimePath n T` and a dependent pair `(a, nodes)`. -/
def timePathEquivSigma (n T : ℕ) :
    TimePath n T ≃ Σ a : Fin T, (Fin (a.val + 2) → Fin n) where
  toFun P := ⟨P.arrival, P.nodes⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqTimePath (n T : ℕ) : DecidableEq (TimePath n T) :=
  (timePathEquivSigma n T).decidableEq

instance instFintypeTimePath (n T : ℕ) : Fintype (TimePath n T) :=
  Fintype.ofEquiv _ (timePathEquivSigma n T).symm

/-- Equality criterion for `TimePath`. -/
theorem TimePath.ext_iff {n T : ℕ} {P Q : TimePath n T} :
    P = Q ↔ ∃ _ : P.arrival = Q.arrival, HEq P.nodes Q.nodes := by
  constructor
  · rintro rfl
    exact ⟨rfl, HEq.rfl⟩
  · rintro ⟨ha, hn⟩
    cases P
    cases Q
    simp only at ha hn
    subst ha
    cases eq_of_heq hn
    rfl

/-- Source node `i` of a path starting at `(i, 0)`. -/
@[expose] def TimePath.src {n T : ℕ} (P : TimePath n T) : Fin n :=
  P.nodes 0

/-- Destination node `j` of a path arriving at `(j, t)`. -/
@[expose] def TimePath.dst {n T : ℕ} (P : TimePath n T) : Fin n :=
  P.nodes (Fin.last (P.arrival.val + 1))

/-- Destination node equals the last node in `P.nodes`. -/
theorem TimePath.dst_eq_last {n T : ℕ} (P : TimePath n T) :
    P.dst = P.nodes (Fin.last (P.arrival.val + 1)) := rfl

/-- Arrival time `t = arrival.val + 1 ∈ {1, …, T}` of a path. -/
@[expose] def TimePath.completionTime {n T : ℕ} (P : TimePath n T) : ℕ :=
  P.arrival.val + 1

/-- Completion time equals `P.arrival.val + 1`. -/
theorem TimePath.completionTime_eq_succ {n T : ℕ} (P : TimePath n T) :
    P.completionTime = P.arrival.val + 1 := rfl

/-- The completion time of any path is at least `1`. -/
theorem TimePath.one_le_completionTime {n T : ℕ} (P : TimePath n T) :
    1 ≤ P.completionTime :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- The completion time of any path is at most the makespan horizon `T`. -/
theorem TimePath.completionTime_le {n T : ℕ} (P : TimePath n T) :
    P.completionTime ≤ T :=
  P.arrival.isLt

/-- Node occupied by path `P` at time step `k` (for `k ≤ P.completionTime`). -/
@[expose] def TimePath.nodeAt {n T : ℕ} (P : TimePath n T) (k : ℕ) (hk : k ≤ P.completionTime) :
    Fin n :=
  P.nodes ⟨k, Nat.lt_succ_of_le hk⟩

/-- Node at time `k` equals `P.nodes ⟨k, _⟩`. -/
theorem TimePath.nodeAt_eq_nodes {n T : ℕ} (P : TimePath n T) (k : ℕ)
    (hk : k ≤ P.completionTime) :
    P.nodeAt k hk = P.nodes ⟨k, Nat.lt_succ_of_le hk⟩ := rfl

/-- At time `0`, a path is at its source node. -/
@[simp]
theorem TimePath.nodeAt_zero {n T : ℕ} (P : TimePath n T) :
    P.nodeAt 0 (Nat.zero_le _) = P.src := by
  simp [TimePath.nodeAt, TimePath.src]

/-- At its completion time, a path is at its destination node. -/
@[simp]
theorem TimePath.nodeAt_completionTime {n T : ℕ} (P : TimePath n T) :
    P.nodeAt P.completionTime le_rfl = P.dst := by
  simp [TimePath.nodeAt, TimePath.dst, TimePath.completionTime, Fin.last]

/-- Predicate asserting that path `P` traverses the physical edge `(a, s) → (b, s + 1)`
(`a ≠ b`) at time step `s`. -/
@[expose] def TimePath.usesPhysEdge {n T : ℕ} (P : TimePath n T) (s : Fin T) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∃ h : s.val < P.completionTime,
    P.nodeAt s.val (le_of_lt h) = a ∧ P.nodeAt (s.val + 1) h = b

instance instDecidableUsesPhysEdge {n T : ℕ} (P : TimePath n T) (s : Fin T) (a b : Fin n) :
    Decidable (P.usesPhysEdge s a b) := by
  unfold TimePath.usesPhysEdge
  infer_instance

/-- Predicate asserting that path `P` uses some physical edge at time step `s`. -/
@[expose] def TimePath.isPhysStep {n T : ℕ} (P : TimePath n T) (s : Fin T) : Prop :=
  ∃ h : s.val < P.completionTime,
    P.nodeAt s.val (le_of_lt h) ≠ P.nodeAt (s.val + 1) h

instance instDecidableIsPhysStep {n T : ℕ} (P : TimePath n T) (s : Fin T) :
    Decidable (P.isPhysStep s) := by
  unfold TimePath.isPhysStep
  infer_instance

/-- Characterization of `isPhysStep` via `nodeAt` inequality. -/
theorem TimePath.isPhysStep_iff_nodeAt_ne {n T : ℕ} (P : TimePath n T) (s : Fin T) :
    P.isPhysStep s ↔ ∃ h : s.val < P.completionTime,
      P.nodeAt s.val (le_of_lt h) ≠ P.nodeAt (s.val + 1) h :=
  Iff.rfl

/-- Characterization of `isPhysStep` via `usesPhysEdge`. -/
theorem TimePath.isPhysStep_iff {n T : ℕ} (P : TimePath n T) (s : Fin T) :
    P.isPhysStep s ↔ ∃ a b, P.usesPhysEdge s a b := by
  constructor
  · rintro ⟨h, hne⟩
    exact ⟨_, _, hne, h, rfl, rfl⟩
  · rintro ⟨a, b, hne, h, ha, hb⟩
    exact ⟨h, ha.symm ▸ hb.symm ▸ hne⟩

/-- At any time step `s`, a path traverses at most one physical edge. -/
theorem TimePath.usesPhysEdge_unique {n T : ℕ} {P : TimePath n T} {s : Fin T}
    {a₁ b₁ a₂ b₂ : Fin n} (h₁ : P.usesPhysEdge s a₁ b₁) (h₂ : P.usesPhysEdge s a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨_, _, ha₁, hb₁⟩
  rcases h₂ with ⟨_, _, ha₂, hb₂⟩
  exact ⟨ha₁.symm.trans ha₂, hb₁.symm.trans hb₂⟩

/-- Number of physical edges traversed by path `P`. -/
@[expose] def TimePath.physEdgeCount {n T : ℕ} (P : TimePath n T) : ℕ :=
  (Finset.univ.filter fun s : Fin T ↦ P.isPhysStep s).card

/-- `physEdgeCount` equals the cardinality of the set of physical steps of `P`. -/
theorem TimePath.physEdgeCount_eq_card {n T : ℕ} (P : TimePath n T) :
    P.physEdgeCount = (Finset.univ.filter fun s : Fin T ↦ P.isPhysStep s).card := rfl

/-- A direct length-1 virtual path `(i, 0) → (i, 1)`. -/
def TimePath.virtualOne {n T : ℕ} (hT : 0 < T) (i : Fin n) : TimePath n T where
  arrival := ⟨0, hT⟩
  nodes := fun _ ↦ i

/-- Source of `TimePath.virtualOne`. -/
@[simp]
theorem TimePath.virtualOne_src {n T : ℕ} (hT : 0 < T) (i : Fin n) :
    (TimePath.virtualOne hT i).src = i := by
  simp [TimePath.virtualOne, TimePath.src]

/-- Destination of `TimePath.virtualOne`. -/
@[simp]
theorem TimePath.virtualOne_dst {n T : ℕ} (hT : 0 < T) (i : Fin n) :
    (TimePath.virtualOne hT i).dst = i := by
  simp [TimePath.virtualOne, TimePath.dst]

/-- Completion time of `TimePath.virtualOne` is `1`. -/
@[simp]
theorem TimePath.virtualOne_completionTime {n T : ℕ} (hT : 0 < T) (i : Fin n) :
    (TimePath.virtualOne hT i).completionTime = 1 := by
  simp [TimePath.virtualOne, TimePath.completionTime]

/-- `TimePath.virtualOne` uses no physical edges. -/
theorem TimePath.virtualOne_not_usesPhysEdge {n T : ℕ} (hT : 0 < T) (i : Fin n)
    (s : Fin T) (a b : Fin n) : ¬ (TimePath.virtualOne hT i).usesPhysEdge s a b := by
  rintro ⟨hne, _, ha, hb⟩
  exact hne (ha.symm.trans hb)

/-- `TimePath.virtualOne` has physical edge count `0`. -/
@[simp]
theorem TimePath.virtualOne_physEdgeCount {n T : ℕ} (hT : 0 < T) (i : Fin n) :
    (TimePath.virtualOne hT i).physEdgeCount = 0 := by
  rw [TimePath.physEdgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  rw [TimePath.isPhysStep_iff] at hs
  rcases hs with ⟨a, b, hab⟩
  exact TimePath.virtualOne_not_usesPhysEdge hT i s a b hab

/-- Injectivity of `TimePath.virtualOne`. -/
theorem TimePath.virtualOne_injective {n T : ℕ} (hT : 0 < T) :
    Function.Injective (TimePath.virtualOne (n := n) hT) := by
  intro i j h
  have := congrArg TimePath.src h
  simpa using this

/-- A direct single-hop path waiting at `i` until step `s`, taking `(i, s) → (j, s + 1)`,
and arriving at `(j, s + 1)`. -/
def TimePath.directHop {n T : ℕ} (s : Fin T) (i j : Fin n) : TimePath n T where
  arrival := s
  nodes := fun k ↦ if k.val ≤ s.val then i else j

/-- Source of `TimePath.directHop`. -/
@[simp]
theorem TimePath.directHop_src {n T : ℕ} (s : Fin T) (i j : Fin n) :
    (TimePath.directHop s i j).src = i := by
  simp [TimePath.src, TimePath.directHop]

/-- Destination of `TimePath.directHop`. -/
@[simp]
theorem TimePath.directHop_dst {n T : ℕ} (s : Fin T) (i j : Fin n) :
    (TimePath.directHop s i j).dst = j := by
  simp [TimePath.dst, TimePath.directHop]

/-- Completion time of `TimePath.directHop`. -/
@[simp]
theorem TimePath.directHop_completionTime {n T : ℕ} (s : Fin T) (i j : Fin n) :
    (TimePath.directHop s i j).completionTime = s.val + 1 := by
  simp [TimePath.completionTime, TimePath.directHop]

/-- Physical edges traversed by `TimePath.directHop`. -/
theorem TimePath.directHop_usesPhysEdge_iff {n T : ℕ} (s r : Fin T) (i j a b : Fin n) :
    (TimePath.directHop s i j).usesPhysEdge r a b ↔
      i ≠ j ∧ r = s ∧ a = i ∧ b = j := by
  constructor
  · rintro ⟨hne, hr, ha, hb⟩
    have hcomp : (TimePath.directHop s i j).completionTime = s.val + 1 :=
      TimePath.directHop_completionTime s i j
    rw [hcomp] at hr
    by_cases hrs : r.val = s.val
    · have heq : r = s := Fin.ext hrs
      subst heq
      have hai : i = a := by simpa [TimePath.nodeAt, TimePath.directHop] using ha
      have hbj : j = b := by simpa [TimePath.nodeAt, TimePath.directHop] using hb
      subst hai; subst hbj
      exact ⟨hne, rfl, rfl, rfl⟩
    · have hrlt : r.val + 1 ≤ s.val := by omega
      have hle : r.val ≤ s.val := by omega
      have hai : i = a := by simpa [TimePath.nodeAt, TimePath.directHop, hle] using ha
      have hbi : i = b := by simpa [TimePath.nodeAt, TimePath.directHop, hrlt] using hb
      exact False.elim (hne (hai.symm.trans hbi))
  · rintro ⟨hij, rfl, rfl, rfl⟩
    refine ⟨hij, by simp, ?_, ?_⟩
    · simp [TimePath.nodeAt, TimePath.directHop]
    · simp [TimePath.nodeAt, TimePath.directHop]

/-- `TimePath.directHop` uses at most one physical edge. -/
theorem TimePath.directHop_physEdgeCount_le_one {n T : ℕ} (s : Fin T) (i j : Fin n) :
    (TimePath.directHop s i j).physEdgeCount ≤ 1 := by
  rw [TimePath.physEdgeCount]
  calc
    (Finset.univ.filter fun r : Fin T ↦ (TimePath.directHop s i j).isPhysStep r).card
      ≤ ({s} : Finset (Fin T)).card := by
        apply Finset.card_le_card
        intro r hr
        rw [Finset.mem_filter] at hr
        rw [TimePath.isPhysStep_iff] at hr
        rcases hr.2 with ⟨a, b, hab⟩
        rw [TimePath.directHop_usesPhysEdge_iff] at hab
        simp [hab.2.1]
    _ = 1 := Finset.card_singleton s

/-- Injectivity of `TimePath.directHop` in `(s, i, j)`. -/
theorem TimePath.directHop_injective {n T : ℕ} {s₁ s₂ : Fin T} {i₁ j₁ i₂ j₂ : Fin n}
    (h : TimePath.directHop s₁ i₁ j₁ = TimePath.directHop s₂ i₂ j₂) :
    s₁ = s₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have hs : s₁ = s₂ := by
    have := congrArg TimePath.arrival h
    simpa [TimePath.directHop] using this
  have hi : i₁ = i₂ := by
    have := congrArg TimePath.src h
    simpa using this
  have hj : j₁ = j₂ := by
    have := congrArg TimePath.dst h
    simpa using this
  exact ⟨hs, hi, hj⟩

/-- Pad a path `P : TimePath n T` with virtual edges so that it arrives at time `T`. -/
def TimePath.padToEnd {n T : ℕ} (hT : 0 < T) (P : TimePath n T) : TimePath n T where
  arrival := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  nodes := fun k ↦
    if hk : k.val ≤ P.completionTime then
      P.nodeAt k.val hk
    else
      P.dst

/-- Padding preserves the source node. -/
@[simp]
theorem TimePath.padToEnd_src {n T : ℕ} (hT : 0 < T) (P : TimePath n T) :
    (P.padToEnd hT).src = P.src := by
  simp [TimePath.src, TimePath.padToEnd, TimePath.nodeAt_zero]

/-- Padding preserves the destination node. -/
@[simp]
theorem TimePath.padToEnd_dst {n T : ℕ} (hT : 0 < T) (P : TimePath n T) :
    (P.padToEnd hT).dst = P.dst := by
  simp only [TimePath.dst, TimePath.padToEnd, Fin.last]
  split_ifs with h
  · have hlen : T - 1 + 1 = T := Nat.sub_add_cancel hT
    have heq : T - 1 + 1 = P.completionTime := by
      have hle := P.completionTime_le
      omega
    have heq' : T - 1 + 1 = P.arrival.val + 1 := heq
    simpa [TimePath.nodeAt, TimePath.dst, Fin.last] using congrArg P.nodes (Fin.ext heq')
  · rfl

/-- Padding yields completion time `T`. -/
@[simp]
theorem TimePath.padToEnd_completionTime {n T : ℕ} (hT : 0 < T) (P : TimePath n T) :
    (P.padToEnd hT).completionTime = T := by
  simp [TimePath.completionTime, TimePath.padToEnd, Nat.sub_add_cancel hT]

/-- Node occupied by `P.padToEnd hT` at step `k ≤ T`. -/
theorem TimePath.padToEnd_nodeAt {n T : ℕ} (hT : 0 < T) (P : TimePath n T)
    (k : ℕ) (hk : k ≤ (P.padToEnd hT).completionTime) :
    (P.padToEnd hT).nodeAt k hk =
      if h : k ≤ P.completionTime then P.nodeAt k h else P.dst := by
  simp [TimePath.nodeAt, TimePath.padToEnd]

/-- Padding preserves the exact set of physical edges traversed. -/
theorem TimePath.padToEnd_usesPhysEdge_iff {n T : ℕ} (hT : 0 < T) (P : TimePath n T)
    (s : Fin T) (a b : Fin n) :
    (P.padToEnd hT).usesPhysEdge s a b ↔ P.usesPhysEdge s a b := by
  constructor
  · rintro ⟨hne, hs_pad, ha, hb⟩
    rw [TimePath.padToEnd_nodeAt] at ha hb
    by_cases hs : s.val < P.completionTime
    · have hle : s.val ≤ P.completionTime := le_of_lt hs
      have hsucc : s.val + 1 ≤ P.completionTime := hs
      rw [dite_eq_left hle] at ha
      rw [dite_eq_left hsucc] at hb
      exact ⟨hne, hs, ha, hb⟩
    · have ha' : P.dst = a := by
        by_cases hle : s.val ≤ P.completionTime
        · have heq : s.val = P.completionTime := le_antisymm hle (Nat.not_lt.mp hs)
          rw [dite_eq_left hle] at ha
          have hdst : P.nodeAt s.val hle = P.dst := by
            simpa [TimePath.nodeAt, TimePath.dst, Fin.last] using
              congrArg P.nodes (Fin.ext heq)
          exact hdst.symm.trans ha
        · rw [dite_eq_right hle] at ha
          exact ha
      have hnot : ¬ s.val + 1 ≤ P.completionTime := by omega
      rw [dite_eq_right hnot] at hb
      exact False.elim (hne (ha'.symm.trans hb))
  · rintro ⟨hne, hs, ha, hb⟩
    have hs_pad : s.val < (P.padToEnd hT).completionTime := by
      rw [TimePath.padToEnd_completionTime]
      exact s.isLt
    refine ⟨hne, hs_pad, ?_, ?_⟩
    · rw [TimePath.padToEnd_nodeAt, dite_eq_left (le_of_lt hs)]
      exact ha
    · rw [TimePath.padToEnd_nodeAt, dite_eq_left (Nat.succ_le_of_lt hs)]
      exact hb

/-- Concatenate two paths `P₁ : TimePath n T₁` (padded to `T₁`) and `P₂ : TimePath n T₂`
obtaining a path in `TimePath n (T₁ + T₂)` arriving at `T₁ + P₂.completionTime`. -/
def TimePath.concat {n T₁ T₂ : ℕ} (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) :
    TimePath n (T₁ + T₂) where
  arrival := ⟨T₁ + P₂.arrival.val, by omega⟩
  nodes := fun k ↦
    if _ : k.val ≤ T₁ then
      if hk₁ : k.val ≤ P₁.completionTime then P₁.nodeAt k.val hk₁ else P₁.dst
    else
      P₂.nodeAt (k.val - T₁) (by
        have hklt : k.val < T₁ + P₂.arrival.val + 2 := k.isLt
        rw [TimePath.completionTime]
        omega)

/-- Source of a concatenated path. -/
@[simp]
theorem TimePath.concat_src {n T₁ T₂ : ℕ} (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) :
    (P₁.concat P₂).src = P₁.src := by
  simp [TimePath.src, TimePath.concat]

/-- Destination of a concatenated path. -/
@[simp]
theorem TimePath.concat_dst {n T₁ T₂ : ℕ} (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) :
    (P₁.concat P₂).dst = P₂.dst := by
  simp only [TimePath.dst, TimePath.concat, Fin.last]
  have hnot : ¬ T₁ + P₂.arrival.val + 1 ≤ T₁ := by omega
  rw [dite_eq_right hnot]
  simpa [TimePath.nodeAt] using
    congrArg P₂.nodes (Fin.ext (by omega : T₁ + P₂.arrival.val + 1 - T₁ = P₂.arrival.val + 1))

/-- Completion time of a concatenated path. -/
@[simp]
theorem TimePath.concat_completionTime {n T₁ T₂ : ℕ} (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) :
    (P₁.concat P₂).completionTime = T₁ + P₂.completionTime := by
  simp only [TimePath.completionTime, TimePath.concat]
  omega

/-- Node occupied by `P₁.concat P₂` at step `k ≤ T₁`. -/
theorem TimePath.concat_nodeAt_le {n T₁ T₂ : ℕ} (P₁ : TimePath n T₁) (P₂ : TimePath n T₂)
    (k : ℕ) (hk : k ≤ T₁) :
    (P₁.concat P₂).nodeAt k (by rw [TimePath.concat_completionTime]; omega) =
      if hk₁ : k ≤ P₁.completionTime then P₁.nodeAt k hk₁ else P₁.dst := by
  simp [TimePath.nodeAt, TimePath.concat, hk]

/-- Node occupied by `P₁.concat P₂` at step `T₁ + k` for `1 ≤ k ≤ P₂.completionTime`. -/
theorem TimePath.concat_nodeAt_gt {n T₁ T₂ : ℕ} (P₁ : TimePath n T₁) (P₂ : TimePath n T₂)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ P₂.completionTime) :
    (P₁.concat P₂).nodeAt (T₁ + k) (by rw [TimePath.concat_completionTime]; omega) =
      P₂.nodeAt k hk2 := by
  have hnot : ¬ T₁ + k ≤ T₁ := by omega
  simp only [TimePath.nodeAt, TimePath.concat, hnot, ↓reduceDIte]
  exact congrArg P₂.nodes (Fin.ext (Nat.add_sub_cancel_left T₁ k))

/-- Physical edge usage of `P₁.concat P₂` in the first half (`s < T₁`). -/
theorem TimePath.concat_usesPhysEdge_left {n T₁ T₂ : ℕ}
    (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) (s : Fin T₁) (a b : Fin n) :
    (P₁.concat P₂).usesPhysEdge (Fin.castAdd T₂ s) a b ↔ P₁.usesPhysEdge s a b := by
  have hsle : s.val ≤ T₁ := le_of_lt s.isLt
  have hs1le : s.val + 1 ≤ T₁ := s.isLt
  constructor
  · rintro ⟨hne, _, ha, hb⟩
    have ha1 := TimePath.concat_nodeAt_le P₁ P₂ s.val hsle
    have hb1 := TimePath.concat_nodeAt_le P₁ P₂ (s.val + 1) hs1le
    simp only [Fin.val_castAdd] at ha hb
    rw [ha1] at ha
    rw [hb1] at hb
    by_cases hs : s.val < P₁.completionTime
    · have hle : s.val ≤ P₁.completionTime := le_of_lt hs
      have hsucc : s.val + 1 ≤ P₁.completionTime := hs
      rw [dite_eq_left hle] at ha
      rw [dite_eq_left hsucc] at hb
      exact ⟨hne, hs, ha, hb⟩
    · have ha' : P₁.dst = a := by
        by_cases hle : s.val ≤ P₁.completionTime
        · have heq : s.val = P₁.completionTime := le_antisymm hle (Nat.not_lt.mp hs)
          rw [dite_eq_left hle] at ha
          have hdst : P₁.nodeAt s.val hle = P₁.dst := by
            simpa [TimePath.nodeAt, TimePath.dst, Fin.last] using
              congrArg P₁.nodes (Fin.ext heq)
          exact hdst.symm.trans ha
        · rw [dite_eq_right hle] at ha
          exact ha
      have hnot : ¬ s.val + 1 ≤ P₁.completionTime := by omega
      rw [dite_eq_right hnot] at hb
      exact False.elim (hne (ha'.symm.trans hb))
  · rintro ⟨hne, hs, ha, hb⟩
    have hlt : (Fin.castAdd T₂ s).val < (P₁.concat P₂).completionTime := by
      rw [TimePath.concat_completionTime, Fin.val_castAdd]
      omega
    refine ⟨hne, hlt, ?_, ?_⟩
    · simp only [Fin.val_castAdd]
      rw [TimePath.concat_nodeAt_le P₁ P₂ s.val hsle, dite_eq_left (le_of_lt hs)]
      exact ha
    · simp only [Fin.val_castAdd]
      rw [TimePath.concat_nodeAt_le P₁ P₂ (s.val + 1) hs1le, dite_eq_left (Nat.succ_le_of_lt hs)]
      exact hb

/-- Physical edge usage of `P₁.concat P₂` in the second half (`T₁ + s`),
assuming `P₁.dst = P₂.src`. -/
theorem TimePath.concat_usesPhysEdge_right {n T₁ T₂ : ℕ}
    (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) (hmid : P₁.dst = P₂.src)
    (s : Fin T₂) (a b : Fin n) :
    (P₁.concat P₂).usesPhysEdge (Fin.natAdd T₁ s) a b ↔ P₂.usesPhysEdge s a b := by
  have hcomp : (P₁.concat P₂).completionTime = T₁ + P₂.completionTime :=
    TimePath.concat_completionTime P₁ P₂
  have hnode_start : ∀ hs : s.val < P₂.completionTime,
      (P₁.concat P₂).nodeAt (T₁ + s.val) (by rw [hcomp]; omega) =
        P₂.nodeAt s.val (le_of_lt hs) := by
    intro hs
    by_cases hs0 : s.val = 0
    · have hle : T₁ + s.val ≤ T₁ := by omega
      rw [TimePath.concat_nodeAt_le P₁ P₂ (T₁ + s.val) hle]
      have hP₂0 : P₂.nodeAt s.val (le_of_lt hs) = P₂.src := by
        simpa [TimePath.nodeAt, TimePath.src] using congrArg P₂.nodes (Fin.ext hs0)
      rw [hP₂0, ← hmid]
      split_ifs with hc
      · have heq : T₁ + s.val = P₁.completionTime := by
          have hP₁le := P₁.completionTime_le
          omega
        simpa [TimePath.nodeAt, TimePath.dst, Fin.last] using congrArg P₁.nodes (Fin.ext heq)
      · rfl
    · have hs1 : 1 ≤ s.val := by omega
      exact TimePath.concat_nodeAt_gt P₁ P₂ s.val hs1 (le_of_lt hs)
  have hnode_end : ∀ hs : s.val < P₂.completionTime,
      (P₁.concat P₂).nodeAt (T₁ + s.val + 1) (by rw [hcomp]; omega) =
        P₂.nodeAt (s.val + 1) hs := by
    intro hs
    have heq : T₁ + s.val + 1 = T₁ + (s.val + 1) := by omega
    have h1 := TimePath.concat_nodeAt_gt P₁ P₂ (s.val + 1) (by omega) hs
    simpa [TimePath.nodeAt, heq] using h1
  constructor
  · rintro ⟨hne, hlt, ha, hb⟩
    have hs : s.val < P₂.completionTime := by
      simp only [Fin.val_natAdd, hcomp] at hlt
      omega
    refine ⟨hne, hs, ?_, ?_⟩
    · rw [← hnode_start hs]
      simpa [Fin.val_natAdd] using ha
    · rw [← hnode_end hs]
      simpa [Fin.val_natAdd] using hb
  · rintro ⟨hne, hs, ha, hb⟩
    have hlt : (Fin.natAdd T₁ s).val < (P₁.concat P₂).completionTime := by
      simp only [Fin.val_natAdd, hcomp]
      omega
    refine ⟨hne, hlt, ?_, ?_⟩
    · simpa [Fin.val_natAdd, hnode_start hs] using ha
    · simpa [Fin.val_natAdd, hnode_end hs] using hb

/-- Clean statement of the first physical edge leaving `P.src`: if `P.src ≠ P.dst`, there is
a step `s : Fin T` with `s.val < P.completionTime` such that `P` traverses a physical edge
`(P.src, s) → (b, s + 1)`. -/
theorem timePath_exists_first_physEdge {n T : ℕ} (P : TimePath n T) (hne : P.src ≠ P.dst) :
    ∃ s : Fin T, s.val < P.completionTime ∧ ∃ b : Fin n, P.usesPhysEdge s P.src b := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k ≤ P.completionTime, P.nodeAt k hk ≠ P.src :=
    ⟨P.completionTime, le_rfl, by simpa using hne.symm⟩
  set m := Nat.find hex
  rcases Nat.find_spec hex with ⟨hm_le, hm_ne⟩
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hzero : P.nodeAt m hm_le = P.src := by
      simpa [TimePath.nodeAt, TimePath.src] using congrArg P.nodes (Fin.ext hm0)
    exact hm_ne hzero
  set s_val := m - 1
  have hs_lt_comp : s_val < P.completionTime := by omega
  have hs_lt_T : s_val < T := lt_of_lt_of_le hs_lt_comp P.completionTime_le
  refine ⟨⟨s_val, hs_lt_T⟩, hs_lt_comp, P.nodeAt (s_val + 1) hs_lt_comp, ?_, hs_lt_comp, ?_, rfl⟩
  · have hsucc : s_val + 1 = m := by omega
    intro heq
    apply hm_ne
    have h1 : P.nodeAt (s_val + 1) hs_lt_comp = P.nodeAt m hm_le := by
      simpa [TimePath.nodeAt] using congrArg P.nodes (Fin.ext hsucc)
    exact h1.symm.trans heq.symm
  · have hlt : s_val < m := by omega
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hnot (le_of_lt hs_lt_comp)

/-- Clean statement of the last physical edge entering `P.dst`: if `P.src ≠ P.dst`, there is
a step `s : Fin T` with `s.val < P.completionTime` such that `P` traverses a physical edge
`(a, s) → (P.dst, s + 1)`. -/
theorem timePath_exists_last_physEdge {n T : ℕ} (P : TimePath n T) (hne : P.src ≠ P.dst) :
    ∃ s : Fin T, s.val < P.completionTime ∧ ∃ a : Fin n, P.usesPhysEdge s a P.dst := by
  classical
  have hex : ∃ d : ℕ, d ≤ P.completionTime ∧
      P.nodeAt (P.completionTime - d) (Nat.sub_le _ _) ≠ P.dst :=
    ⟨P.completionTime, le_rfl, by simpa [Nat.sub_self] using hne⟩
  set d := Nat.find hex
  rcases Nat.find_spec hex with ⟨hd_le, hd_ne⟩
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hcomp : P.completionTime = P.arrival.val + 1 := rfl
    have hzero : P.nodeAt (P.completionTime - d) (Nat.sub_le _ _) = P.dst := by
      simpa [TimePath.nodeAt, TimePath.dst, Fin.last] using
        congrArg P.nodes (Fin.ext (by omega : P.completionTime - d = P.arrival.val + 1))
    exact hd_ne hzero
  set s_val := P.completionTime - d
  have hs_lt_comp : s_val < P.completionTime := by omega
  have hs_lt_T : s_val < T := lt_of_lt_of_le hs_lt_comp P.completionTime_le
  refine ⟨⟨s_val, hs_lt_T⟩, hs_lt_comp, P.nodeAt s_val (le_of_lt hs_lt_comp),
    hd_ne, hs_lt_comp, rfl, ?_⟩
  have hlt : d - 1 < d := by omega
  have hnot := Nat.find_min hex hlt
  push Not at hnot
  have h1 := hnot (by omega)
  have heq : s_val + 1 = P.completionTime - (d - 1) := by omega
  have hnode : P.nodeAt (s_val + 1) hs_lt_comp =
      P.nodeAt (P.completionTime - (d - 1)) (Nat.sub_le _ _) := by
    simpa [TimePath.nodeAt] using congrArg P.nodes (Fin.ext heq)
  exact hnode.trans h1

/-! ### Physical Matchings and Connection Schedules -/

/-- A physical matching at a single time step: directed edges `(u, v)` with `u ≠ v`
such that every node has out-degree at most `1` and in-degree at most `1`. -/
@[ext]
structure StepMatching (n : ℕ) where
  /-- Outgoing physical edge target from each node, if matched. -/
  outEdge : Fin n → Option (Fin n)
  /-- Physical edges connect distinct nodes. -/
  irrefl : ∀ u v, outEdge u = some v → u ≠ v
  /-- Each destination node has in-degree at most `1`. -/
  inDeg_le_one : ∀ u₁ u₂ v, outEdge u₁ = some v → outEdge u₂ = some v → u₁ = u₂

/-- The empty matching with no physical edges. -/
def StepMatching.empty (n : ℕ) : StepMatching n where
  outEdge := fun _ ↦ none
  irrefl := fun _ _ h ↦ by cases h
  inDeg_le_one := fun _ _ _ h _ ↦ by cases h

/-- Construct a `StepMatching` from a permutation by dropping fixed points. -/
def StepMatching.ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : StepMatching n where
  outEdge := fun u ↦ if π u = u then none else some (π u)
  irrefl := fun u v h ↦ by
    by_cases hfix : π u = u
    · simp only [hfix, ↓reduceIte, reduceCtorEq] at h
    · simp only [hfix, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact Ne.symm hfix
  inDeg_le_one := fun u₁ u₂ v h₁ h₂ ↦ by
    by_cases hf₁ : π u₁ = u₁
    · simp only [hf₁, ↓reduceIte, reduceCtorEq] at h₁
    · by_cases hf₂ : π u₂ = u₂
      · simp only [hf₂, ↓reduceIte, reduceCtorEq] at h₂
      · simp only [hf₁, ↓reduceIte, Option.some.injEq] at h₁
        simp only [hf₂, ↓reduceIte, Option.some.injEq] at h₂
        exact π.injective (h₁.trans h₂.symm)

/-- Value of `(StepMatching.ofPerm π).outEdge u` when `π u ≠ u`. -/
theorem StepMatching.ofPerm_outEdge_of_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {u : Fin n}
    (h : π u ≠ u) : (StepMatching.ofPerm π).outEdge u = some (π u) := by
  simp [StepMatching.ofPerm, h]

/-- A connection schedule of makespan `T`: a sequence of `T` physical matchings. -/
abbrev ConnectionSchedule (n T : ℕ) := Fin T → StepMatching n

/-- Concatenate two connection schedules `M₁` (length `T₁`) and `M₂` (length `T₂`). -/
def ConnectionSchedule.append {n T₁ T₂ : ℕ}
    (M₁ : ConnectionSchedule n T₁) (M₂ : ConnectionSchedule n T₂) :
    ConnectionSchedule n (T₁ + T₂) :=
  Fin.addCases M₁ M₂

/-- Value of `ConnectionSchedule.append` on the first segment. -/
@[simp]
theorem ConnectionSchedule.append_castAdd {n T₁ T₂ : ℕ}
    (M₁ : ConnectionSchedule n T₁) (M₂ : ConnectionSchedule n T₂) (s : Fin T₁) :
    (M₁.append M₂) (Fin.castAdd T₂ s) = M₁ s :=
  Fin.addCases_left s

/-- Value of `ConnectionSchedule.append` on the second segment. -/
@[simp]
theorem ConnectionSchedule.append_natAdd {n T₁ T₂ : ℕ}
    (M₁ : ConnectionSchedule n T₁) (M₂ : ConnectionSchedule n T₂) (s : Fin T₂) :
    (M₁.append M₂) (Fin.natAdd T₁ s) = M₂ s :=
  Fin.addCases_right s

/-! ### Flows, Feasibility, Directness, and Integrality -/

/-- Total flow carried by the physical edge `(a, s) → (b, s + 1)`. -/
@[expose] def physEdgeFlow {n T : ℕ} (f : TimePath n T → ℝ) (s : Fin T) (a b : Fin n) : ℝ :=
  ∑ P : TimePath n T with P.usesPhysEdge s a b, f P

/-- Expansion of `physEdgeFlow` as a filtered sum over paths. -/
theorem physEdgeFlow_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) (s : Fin T) (a b : Fin n) :
    physEdgeFlow f s a b = ∑ P : TimePath n T with P.usesPhysEdge s a b, f P := rfl

/-- Total outgoing physical flow leaving node `(a, s)` at time step `s`. -/
@[expose] def outPhysFlow {n T : ℕ} (f : TimePath n T → ℝ) (s : Fin T) (a : Fin n) : ℝ :=
  ∑ b : Fin n, physEdgeFlow f s a b

/-- Expansion of `outPhysFlow` as a sum over outgoing endpoints. -/
theorem outPhysFlow_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) (s : Fin T) (a : Fin n) :
    outPhysFlow f s a = ∑ b : Fin n, physEdgeFlow f s a b := rfl

/-- Total incoming physical flow entering node `(b, s + 1)` at time step `s`. -/
@[expose] def inPhysFlow {n T : ℕ} (f : TimePath n T → ℝ) (s : Fin T) (b : Fin n) : ℝ :=
  ∑ a : Fin n, physEdgeFlow f s a b

/-- Expansion of `inPhysFlow` as a sum over incoming endpoints. -/
theorem inPhysFlow_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) (s : Fin T) (b : Fin n) :
    inPhysFlow f s b = ∑ a : Fin n, physEdgeFlow f s a b := rfl

/-- Total flow routed from source `i` to destination `j` across all arrival times. -/
@[expose] def pairFlow {n T : ℕ} (f : TimePath n T → ℝ) (i j : Fin n) : ℝ :=
  ∑ P : TimePath n T with P.src = i ∧ P.dst = j, f P

/-- Expansion of `pairFlow` as a filtered sum over paths. -/
theorem pairFlow_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) (i j : Fin n) :
    pairFlow f i j = ∑ P : TimePath n T with P.src = i ∧ P.dst = j, f P := rfl

/-- Feasibility of an indirect fractional routing `f` of makespan `T` for demand matrix `D`:
nonnegativity, fractional-matching sender/receiver capacity `≤ 1` at every `(v, s)`,
and demand satisfaction `pairFlow f i j ≥ D i j` for all `i, j`. -/
structure IsFeasibleRouting {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : TimePath n T → ℝ) : Prop where
  /-- Every path carries nonnegative flow. -/
  nonneg : ∀ P, 0 ≤ f P
  /-- Outgoing physical flow from each `(a, s)` is at most `1`. -/
  out_cap : ∀ s a, outPhysFlow f s a ≤ 1
  /-- Incoming physical flow into each `(b, s + 1)` is at most `1`. -/
  in_cap : ∀ s b, inPhysFlow f s b ≤ 1
  /-- Every source-destination demand is satisfied. -/
  demand_sat : ∀ i j, D i j ≤ pairFlow f i j

/-- A routing `f` is direct if every positive-flow path uses at most one physical edge. -/
@[expose] def IsDirect {n T : ℕ} (f : TimePath n T → ℝ) : Prop :=
  ∀ P : TimePath n T, 0 < f P → P.physEdgeCount ≤ 1

/-- A routing `f` is integral if at every time step each node has at most one outgoing
and at most one incoming physical edge carrying positive flow. -/
structure IsIntegral {n T : ℕ} (f : TimePath n T → ℝ) : Prop where
  /-- Each node has at most one outgoing physical edge with positive flow at step `s`. -/
  out_unique : ∀ s a b₁ b₂,
    0 < physEdgeFlow f s a b₁ → 0 < physEdgeFlow f s a b₂ → b₁ = b₂
  /-- Each node has at most one incoming physical edge with positive flow at step `s`. -/
  in_unique : ∀ s a₁ a₂ b,
    0 < physEdgeFlow f s a₁ b → 0 < physEdgeFlow f s a₂ b → a₁ = a₂

/-- A routing `f` is supported on connection schedule `M` if every physical edge traversed
by any positive-flow path belongs to `M`. -/
@[expose] def UsesSchedule {n T : ℕ} (f : TimePath n T → ℝ) (M : ConnectionSchedule n T) : Prop :=
  ∀ P : TimePath n T, 0 < f P → ∀ s a b, P.usesPhysEdge s a b → (M s).outEdge a = some b

/-- Physical edge flow is nonnegative for a nonnegative flow. -/
theorem physEdgeFlow_nonneg {n T : ℕ} {f : TimePath n T → ℝ} (hf : ∀ P, 0 ≤ f P)
    (s : Fin T) (a b : Fin n) : 0 ≤ physEdgeFlow f s a b :=
  Finset.sum_nonneg fun P _ ↦ hf P

/-- Each single physical edge has flow at most `1` under any feasible routing. -/
theorem IsFeasibleRouting.physEdgeFlow_le_one {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f) (s : Fin T) (a b : Fin n) :
    physEdgeFlow f s a b ≤ 1 := by
  calc
    physEdgeFlow f s a b
      ≤ ∑ b' : Fin n, physEdgeFlow f s a b' :=
        Finset.single_le_sum (fun b' _ ↦ physEdgeFlow_nonneg hf.nonneg s a b') (Finset.mem_univ b)
    _ = outPhysFlow f s a := rfl
    _ ≤ 1 := hf.out_cap s a

/-- Double-counting identity: total physical edge load across all steps and node pairs
equals the flow-weighted sum of `physEdgeCount`. -/
theorem sum_physEdgeFlow_eq_sum_physEdgeCount {n T : ℕ} (f : TimePath n T → ℝ) :
    ∑ s : Fin T, ∑ a : Fin n, ∑ b : Fin n, physEdgeFlow f s a b =
      ∑ P : TimePath n T, (P.physEdgeCount : ℝ) * f P := by
  have hstep : ∀ s : Fin T,
      ∑ a : Fin n, ∑ b : Fin n, physEdgeFlow f s a b =
        ∑ P : TimePath n T, if P.isPhysStep s then f P else 0 := by
    intro s
    simp only [physEdgeFlow, Finset.sum_filter]
    have hcomm :
        ∑ a : Fin n, ∑ b : Fin n, ∑ P : TimePath n T,
          (if P.usesPhysEdge s a b then f P else 0) =
        ∑ P : TimePath n T, ∑ a : Fin n, ∑ b : Fin n,
          (if P.usesPhysEdge s a b then f P else 0) := by
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ P : TimePath n T,
            (if P.usesPhysEdge s a b then f P else 0)
          = ∑ a : Fin n, ∑ P : TimePath n T, ∑ b : Fin n,
              (if P.usesPhysEdge s a b then f P else 0) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ P : TimePath n T, ∑ a : Fin n, ∑ b : Fin n,
              (if P.usesPhysEdge s a b then f P else 0) := Finset.sum_comm
    rw [hcomm]
    apply Finset.sum_congr rfl
    intro P _
    by_cases hp : P.isPhysStep s
    · simp only [hp, ↓reduceIte]
      rcases (TimePath.isPhysStep_iff P s).mp hp with ⟨a₀, b₀, h₀⟩
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp only [h₀, ↓reduceIte]
        · intro b _ hb
          have hnot : ¬ P.usesPhysEdge s a₀ b := fun h ↦
            hb (TimePath.usesPhysEdge_unique h₀ h).2.symm
          simp only [hnot, ↓reduceIte]
        · intro hm; exact False.elim (hm (Finset.mem_univ b₀))
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        have hnot : ¬ P.usesPhysEdge s a b := fun h ↦
          ha (TimePath.usesPhysEdge_unique h₀ h).1.symm
        simp only [hnot, ↓reduceIte]
      · intro hm; exact False.elim (hm (Finset.mem_univ a₀))
    · simp only [hp, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      have hnot : ¬ P.usesPhysEdge s a b := fun h ↦
        hp ((TimePath.isPhysStep_iff P s).mpr ⟨a, b, h⟩)
      simp only [hnot, ↓reduceIte]
  calc
    ∑ s : Fin T, ∑ a : Fin n, ∑ b : Fin n, physEdgeFlow f s a b
      = ∑ s : Fin T, ∑ P : TimePath n T, if P.isPhysStep s then f P else 0 :=
        Finset.sum_congr rfl fun s _ ↦ hstep s
    _ = ∑ P : TimePath n T, ∑ s : Fin T, if P.isPhysStep s then f P else 0 :=
        Finset.sum_comm
    _ = ∑ P : TimePath n T, (P.physEdgeCount : ℝ) * f P := by
        apply Finset.sum_congr rfl
        intro P _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, TimePath.physEdgeCount]

/-- If a nonnegative routing is supported on a connection schedule `M` and every physical edge
has flow `≤ 1`, then `outPhysFlow` is `≤ 1`. -/
theorem outPhysFlow_le_one_of_usesSchedule {n T : ℕ} {f : TimePath n T → ℝ}
    {M : ConnectionSchedule n T} (hf : ∀ P, 0 ≤ f P) (hM : UsesSchedule f M)
    (hcap : ∀ s a b, physEdgeFlow f s a b ≤ 1) (s : Fin T) (a : Fin n) :
    outPhysFlow f s a ≤ 1 := by
  have hzero : ∀ b, (M s).outEdge a ≠ some b → physEdgeFlow f s a b = 0 := by
    intro b hne
    apply Finset.sum_eq_zero
    intro P hP
    rw [Finset.mem_filter] at hP
    by_contra hnz
    have hpos : 0 < f P := lt_of_le_of_ne (hf P) (Ne.symm hnz)
    exact hne (hM P hpos s a b hP.2)
  cases h : (M s).outEdge a with
  | none =>
    have : outPhysFlow f s a = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      exact hzero b (by simp [h])
    linarith
  | some b₀ =>
    have : outPhysFlow f s a = physEdgeFlow f s a b₀ := by
      rw [outPhysFlow, Finset.sum_eq_single b₀]
      · intro b _ hne
        exact hzero b (by simp [h, Ne.symm hne])
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ b₀))
    rw [this]
    exact hcap s a b₀

/-- Incoming capacity version of `outPhysFlow_le_one_of_usesSchedule`. -/
theorem inPhysFlow_le_one_of_usesSchedule {n T : ℕ} {f : TimePath n T → ℝ}
    {M : ConnectionSchedule n T} (hf : ∀ P, 0 ≤ f P) (hM : UsesSchedule f M)
    (hcap : ∀ s a b, physEdgeFlow f s a b ≤ 1) (s : Fin T) (b : Fin n) :
    inPhysFlow f s b ≤ 1 := by
  have hzero : ∀ a, (M s).outEdge a ≠ some b → physEdgeFlow f s a b = 0 := by
    intro a hne
    apply Finset.sum_eq_zero
    intro P hP
    rw [Finset.mem_filter] at hP
    by_contra hnz
    have hpos : 0 < f P := lt_of_le_of_ne (hf P) (Ne.symm hnz)
    exact hne (hM P hpos s a b hP.2)
  by_cases hex : ∃ a₀, (M s).outEdge a₀ = some b
  · rcases hex with ⟨a₀, ha₀⟩
    have : inPhysFlow f s b = physEdgeFlow f s a₀ b := by
      rw [inPhysFlow, Finset.sum_eq_single a₀]
      · intro a _ hne
        exact hzero a fun h ↦ hne ((M s).inDeg_le_one a a₀ b h ha₀)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ a₀))
    rw [this]
    exact hcap s a₀ b
  · push Not at hex
    have : inPhysFlow f s b = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hzero a (hex a)
    linarith

/-- Any nonnegative flow supported on a connection schedule is integral. -/
theorem isIntegral_of_usesSchedule {n T : ℕ} {f : TimePath n T → ℝ}
    {M : ConnectionSchedule n T} (hf : ∀ P, 0 ≤ f P) (hM : UsesSchedule f M) :
    IsIntegral f := by
  have hpos_edge : ∀ s a b, 0 < physEdgeFlow f s a b → (M s).outEdge a = some b := by
    intro s a b hpos
    by_contra hne
    have h0 : physEdgeFlow f s a b = 0 := by
      apply Finset.sum_eq_zero
      intro P hP
      rw [Finset.mem_filter] at hP
      by_contra hnz
      exact hne (hM P (lt_of_le_of_ne (hf P) (Ne.symm hnz)) s a b hP.2)
    linarith
  refine ⟨?_, ?_⟩
  · intro s a b₁ b₂ h₁ h₂
    have e₁ := hpos_edge s a b₁ h₁
    have e₂ := hpos_edge s a b₂ h₂
    rw [e₁] at e₂
    exact Option.some.inj e₂
  · intro s a₁ a₂ b h₁ h₂
    exact (M s).inDeg_le_one a₁ a₂ b (hpos_edge s a₁ b h₁) (hpos_edge s a₂ b h₂)

/-- Conversely, every nonnegative integral routing is supported on a connection schedule. -/
theorem exists_connectionSchedule_of_isIntegral {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) (hint : IsIntegral f) :
    ∃ M : ConnectionSchedule n T, UsesSchedule f M := by
  classical
  let M : ConnectionSchedule n T := fun s ↦
    { outEdge := fun a ↦
        if h : ∃ b, 0 < physEdgeFlow f s a b then some (Classical.choose h) else none
      irrefl := fun u v h ↦ by
        by_cases hex : ∃ b, 0 < physEdgeFlow f s u b
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
          have hpos : 0 < physEdgeFlow f s u v := h ▸ Classical.choose_spec hex
          intro heq
          subst heq
          have h0 : physEdgeFlow f s u u = 0 := by
            apply Finset.sum_eq_zero
            intro P hP
            rw [Finset.mem_filter] at hP
            exact False.elim (hP.2.1 rfl)
          linarith
        · simp [hex] at h
      inDeg_le_one := fun u₁ u₂ v h₁ h₂ ↦ by
        by_cases hex₁ : ∃ b, 0 < physEdgeFlow f s u₁ b
        · by_cases hex₂ : ∃ b, 0 < physEdgeFlow f s u₂ b
          · simp only [hex₁, ↓reduceDIte, Option.some.injEq] at h₁
            simp only [hex₂, ↓reduceDIte, Option.some.injEq] at h₂
            have hp₁ : 0 < physEdgeFlow f s u₁ v := h₁ ▸ Classical.choose_spec hex₁
            have hp₂ : 0 < physEdgeFlow f s u₂ v := h₂ ▸ Classical.choose_spec hex₂
            exact hint.in_unique s u₁ u₂ v hp₁ hp₂
          · simp [hex₂] at h₂
        · simp [hex₁] at h₁ }
  refine ⟨M, fun P hP s a b hab ↦ ?_⟩
  have hpos : 0 < physEdgeFlow f s a b := by
    calc
      0 < f P := hP
      _ ≤ ∑ Q : TimePath n T with Q.usesPhysEdge s a b, f Q :=
        Finset.single_le_sum (fun Q _ ↦ hf Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hab⟩)
  have hex : ∃ b', 0 < physEdgeFlow f s a b' := ⟨b, hpos⟩
  have hcho : Classical.choose hex = b :=
    hint.out_unique s a (Classical.choose hex) b (Classical.choose_spec hex) hpos
  simp [M, hex, hcho]

/-! ### Demand Matrix Quantities and Objective Functionals -/

/-- Total demand `∑ i, ∑ j, D i j`. -/
@[expose] def totalDemand {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, D i j

/-- Expansion of `totalDemand` as a double sum over matrix entries. -/
theorem totalDemand_eq_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    totalDemand D = ∑ i : Fin n, ∑ j : Fin n, D i j := rfl

/-- Total completion time `∑ P, P.completionTime * f P`. -/
@[expose] def totalCompletionTime {n T : ℕ} (f : TimePath n T → ℝ) : ℝ :=
  ∑ P : TimePath n T, (P.completionTime : ℝ) * f P

/-- Expansion of `totalCompletionTime` as a sum over paths. -/
theorem totalCompletionTime_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) :
    totalCompletionTime f = ∑ P : TimePath n T, (P.completionTime : ℝ) * f P := rfl

/-- Average completion time `totalCompletionTime f / totalDemand D` (Section 3, line 743). -/
@[expose] noncomputable def avgCompletionTime {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : TimePath n T → ℝ) : ℝ :=
  totalCompletionTime f / totalDemand D

/-- `avgCompletionTime` equals `totalCompletionTime f / totalDemand D`. -/
theorem avgCompletionTime_eq_div {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : TimePath n T → ℝ) :
    avgCompletionTime D f = totalCompletionTime f / totalDemand D := rfl

/-- Row sum (total outgoing demand from sender `i`). -/
@[expose] def rowSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, D i j

/-- Expansion of `rowSum` as a sum over columns. -/
theorem rowSum_eq_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowSum D i = ∑ j : Fin n, D i j := rfl

/-- Column sum (total incoming demand into receiver `j`). -/
@[expose] def colSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, D i j

/-- Expansion of `colSum` as a sum over rows. -/
theorem colSum_eq_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colSum D j = ∑ i : Fin n, D i j := rfl

/-- Maximum row or column sum of a demand matrix `D` (0 if `n = 0`). -/
def maxRowColSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, h⟩, Finset.mem_univ _⟩
    max (Finset.univ.sup' hne (rowSum D)) (Finset.univ.sup' hne (colSum D))
  else
    0

/-- Every row sum is bounded by `maxRowColSum D`. -/
theorem rowSum_le_maxRowColSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowSum D i ≤ maxRowColSum D := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  simp only [maxRowColSum, hn, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (rowSum D) (Finset.mem_univ i)) (le_max_left _ _)

/-- Every column sum is bounded by `maxRowColSum D`. -/
theorem colSum_le_maxRowColSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colSum D j ≤ maxRowColSum D := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  simp only [maxRowColSum, hn, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (colSum D) (Finset.mem_univ j)) (le_max_right _ _)

/-- `maxRowColSum D ≤ B` iff every row sum and every column sum is at most `B` (for `0 < n`). -/
theorem maxRowColSum_le_iff {n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin n) ℝ) (B : ℝ) :
    maxRowColSum D ≤ B ↔ (∀ i, rowSum D i ≤ B) ∧ (∀ j, colSum D j ≤ B) := by
  simp only [maxRowColSum, hn, ↓reduceDIte, max_le_iff]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨fun i ↦ le_trans (Finset.le_sup' (rowSum D) (Finset.mem_univ i)) hr,
      fun j ↦ le_trans (Finset.le_sup' (colSum D) (Finset.mem_univ j)) hc⟩
  · rintro ⟨hr, hc⟩
    exact ⟨Finset.sup'_le _ _ fun i _ ↦ hr i, Finset.sup'_le _ _ fun j _ ↦ hc j⟩

/-- For `0 < n`, `maxRowColSum D` is attained by some row sum or some column sum. -/
theorem exists_rowSum_or_colSum_eq_maxRowColSum {n : ℕ} (hn : 0 < n)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (∃ i, rowSum D i = maxRowColSum D) ∨ (∃ j, colSum D j = maxRowColSum D) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [maxRowColSum, hn, ↓reduceDIte]
  rcases max_choice (Finset.univ.sup' hne (rowSum D)) (Finset.univ.sup' hne (colSum D)) with
    h | h
  · rw [h]
    rcases Finset.exists_mem_eq_sup' hne (rowSum D) with ⟨i, _, hi⟩
    exact Or.inl ⟨i, hi.symm⟩
  · rw [h]
    rcases Finset.exists_mem_eq_sup' hne (colSum D) with ⟨j, _, hj⟩
    exact Or.inr ⟨j, hj.symm⟩

/-- `maxRowColSum D` is nonnegative when all entries of `D` are nonnegative. -/
theorem maxRowColSum_nonneg {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, 0 ≤ D i j) : 0 ≤ maxRowColSum D := by
  by_cases hn : 0 < n
  · exact le_trans (Finset.sum_nonneg fun j _ ↦ hD ⟨0, hn⟩ j) (rowSum_le_maxRowColSum D ⟨0, hn⟩)
  · simp [maxRowColSum, hn]

/-- Uniform demand matrix with every entry equal to `B / n`. -/
noncomputable def uniformDemand (n : ℕ) (B : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ B / (n : ℝ)

/-- Every entry of `uniformDemand n B` is `B / n`. -/
@[simp]
theorem uniformDemand_apply (n : ℕ) (B : ℝ) (i j : Fin n) :
    uniformDemand n B i j = B / (n : ℝ) := by
  simp [uniformDemand]

/-- Row sum of `uniformDemand n B` is `B` (for `0 < n`). -/
@[simp]
theorem rowSum_uniformDemand {n : ℕ} (hn : 0 < n) (B : ℝ) (i : Fin n) :
    rowSum (uniformDemand n B) i = B := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp [rowSum, uniformDemand, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn']

/-- Column sum of `uniformDemand n B` is `B` (for `0 < n`). -/
@[simp]
theorem colSum_uniformDemand {n : ℕ} (hn : 0 < n) (B : ℝ) (j : Fin n) :
    colSum (uniformDemand n B) j = B := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp [colSum, uniformDemand, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn']

/-- Maximum row/column sum of `uniformDemand n B` is `B` (for `0 < n`). -/
@[simp]
theorem maxRowColSum_uniformDemand {n : ℕ} (hn : 0 < n) (B : ℝ) :
    maxRowColSum (uniformDemand n B) = B := by
  apply le_antisymm
  · rw [maxRowColSum_le_iff hn]
    exact ⟨fun i ↦ le_of_eq (rowSum_uniformDemand hn B i),
      fun j ↦ le_of_eq (colSum_uniformDemand hn B j)⟩
  · simpa [rowSum_uniformDemand hn B ⟨0, hn⟩] using
      rowSum_le_maxRowColSum (uniformDemand n B) ⟨0, hn⟩

/-- Total demand of `uniformDemand n B` is `n * B` (for `0 < n`). -/
@[simp]
theorem totalDemand_uniformDemand {n : ℕ} (hn : 0 < n) (B : ℝ) :
    totalDemand (uniformDemand n B) = (n : ℝ) * B := by
  simp only [totalDemand]
  trans ∑ i : Fin n, rowSum (uniformDemand n B) i
  · rfl
  · simp [rowSum_uniformDemand hn B]

/-- Off-diagonal projection of a demand matrix (zeroes out `D i i`). -/
def offDiagDemand {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else D i j

/-- Entry of `offDiagDemand D`. -/
@[simp]
theorem offDiagDemand_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    offDiagDemand D i j = if i = j then 0 else D i j := by
  simp [offDiagDemand]

/-- Total demand splits into diagonal and off-diagonal parts. -/
theorem totalDemand_eq_diag_add_offDiag {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    totalDemand D = (∑ i : Fin n, D i i) + totalDemand (offDiagDemand D) := by
  simp only [totalDemand, offDiagDemand_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : ∑ j : Fin n, (if i = j then 0 else D i j) =
      (∑ j : Fin n, D i j) - D i i := by
    have hsplit : ∑ j : Fin n, D i j =
        (∑ j : Fin n, if i = j then D i j else 0) +
        ∑ j : Fin n, if i = j then 0 else D i j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    have hdiag : (∑ j : Fin n, if i = j then D i j else 0) = D i i := by
      simp
    linarith
  linarith

/-- Total completion time is nonnegative for nonnegative flows. -/
theorem totalCompletionTime_nonneg {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) : 0 ≤ totalCompletionTime f :=
  Finset.sum_nonneg fun P _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf P)

/-- Total completion time is at most `T * ∑ P, f P`. -/
theorem totalCompletionTime_le_makespan_mul_sum {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) :
    totalCompletionTime f ≤ (T : ℝ) * ∑ P : TimePath n T, f P := by
  rw [totalCompletionTime, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro P _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.completionTime_le) (hf P)

/-- Sum of `f P` over all paths equals the sum of `pairFlow f i j` over all `(i, j)`. -/
theorem sum_pairFlow_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, pairFlow f i j = ∑ P : TimePath n T, f P := by
  classical
  simp only [pairFlow]
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun P : TimePath n T ↦ (P.src, P.dst))
    (t := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr _ fun _ _ ↦ rfl
  ext P
  simp [Prod.ext_iff]

/-- If a nonnegative flow achieves exact demand satisfaction `pairFlow f i j = D i j`
and `0 < totalDemand D`, then its average completion time is at most its makespan `T`. -/
theorem avgCompletionTime_le_makespan_of_exact {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {f : TimePath n T → ℝ} (hf : ∀ P, 0 ≤ f P)
    (hexact : ∀ i j, pairFlow f i j = D i j) (hDpos : 0 < totalDemand D) :
    avgCompletionTime D f ≤ (T : ℝ) := by
  rw [avgCompletionTime, div_le_iff₀ hDpos]
  have hsum : ∑ P : TimePath n T, f P = totalDemand D := by
    rw [← sum_pairFlow_eq_sum]
    simp only [totalDemand]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hexact i j
  calc
    totalCompletionTime f ≤ (T : ℝ) * ∑ P : TimePath n T, f P :=
      totalCompletionTime_le_makespan_mul_sum hf
    _ = (T : ℝ) * totalDemand D := by rw [hsum]

/-- Total completion time is at least `totalDemand D` for any feasible routing. -/
theorem totalDemand_le_totalCompletionTime {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f) :
    totalDemand D ≤ totalCompletionTime f := by
  calc
    totalDemand D = ∑ i : Fin n, ∑ j : Fin n, D i j := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, pairFlow f i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf.demand_sat i j
    _ = ∑ P : TimePath n T, f P := sum_pairFlow_eq_sum f
    _ ≤ ∑ P : TimePath n T, (P.completionTime : ℝ) * f P := by
      apply Finset.sum_le_sum
      intro P _
      have h1 : (1 : ℝ) ≤ (P.completionTime : ℝ) := by
        exact_mod_cast P.one_le_completionTime
      nlinarith [hf.nonneg P]

/-- Every feasible routing for a nonzero nonnegative demand matrix has makespan at least `1`. -/
theorem one_le_makespan_of_pos_demand {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f)
    (hpos : ∃ i j, 0 < D i j) : 1 ≤ T := by
  rcases hpos with ⟨i, j, hij⟩
  by_contra h0
  have hT0 : T = 0 := by omega
  subst hT0
  have hempty : IsEmpty (TimePath n 0) := ⟨fun P ↦ Fin.elim0 P.arrival⟩
  have hpf : pairFlow f i j = 0 := by
    simp [pairFlow]
  linarith [hf.demand_sat i j]

/-- Earliest arrival time `t ∈ {1, …, P.completionTime}` at which path `P` occupies node `v`,
defaulting to `P.completionTime` if `v` is never visited (Section 2, line 721). -/
def TimePath.earliestVisit {n T : ℕ} (P : TimePath n T) (v : Fin n) : ℕ :=
  if h : ∃ k : Fin P.completionTime, P.nodeAt (k.val + 1) k.isLt = v then
    ((Finset.univ.filter fun k : Fin P.completionTime ↦
      P.nodeAt (k.val + 1) k.isLt = v).min'
        (by
          rcases h with ⟨k, hk⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)).val + 1
  else
    P.completionTime

/-- Total early-arrival completion time (charging each path the earliest `t ≥ 1` at which
it reaches its destination `P.dst`). -/
@[expose] def totalEarlyCompletionTime {n T : ℕ} (f : TimePath n T → ℝ) : ℝ :=
  ∑ P : TimePath n T, (P.earliestVisit P.dst : ℝ) * f P

/-- Expansion of `totalEarlyCompletionTime` as a sum over paths. -/
theorem totalEarlyCompletionTime_eq_sum {n T : ℕ} (f : TimePath n T → ℝ) :
    totalEarlyCompletionTime f = ∑ P : TimePath n T, (P.earliestVisit P.dst : ℝ) * f P := rfl

/-- Average early-arrival completion time. -/
@[expose] noncomputable def avgEarlyCompletionTime {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : TimePath n T → ℝ) : ℝ :=
  totalEarlyCompletionTime f / totalDemand D

/-- `avgEarlyCompletionTime` equals `totalEarlyCompletionTime f / totalDemand D`. -/
theorem avgEarlyCompletionTime_eq_div {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : TimePath n T → ℝ) :
    avgEarlyCompletionTime D f = totalEarlyCompletionTime f / totalDemand D := rfl

/-- If `P` never visits `v` at any time `k ∈ {1, …, t}`, then `t < P.earliestVisit v`
(provided `t < P.completionTime`). -/
theorem TimePath.lt_earliestVisit_of_not_visited {n T : ℕ} (P : TimePath n T)
    (v : Fin n) (t : ℕ) (ht : t < P.completionTime)
    (hno : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ t) → P.nodeAt k (le_of_lt (lt_of_le_of_lt hk ht)) ≠ v) :
    t < P.earliestVisit v := by
  unfold TimePath.earliestVisit
  split_ifs with h
  · have hne : (Finset.univ.filter fun k : Fin P.completionTime ↦
        P.nodeAt (k.val + 1) k.isLt = v).Nonempty := by
      rcases h with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have hmem := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hmem
    by_contra hle
    have hlt : ((Finset.univ.filter fun k : Fin P.completionTime ↦
        P.nodeAt (k.val + 1) k.isLt = v).min' hne).val + 1 ≤ t := by omega
    exact hno _ (Nat.succ_le_succ (Nat.zero_le _)) hlt hmem.2
  · exact ht

end Papers.arxiv_2511_12854
