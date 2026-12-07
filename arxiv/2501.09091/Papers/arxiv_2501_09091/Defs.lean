module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Precedence-Constrained Unit-Time Scheduling (`arXiv:2501.09091`)

This module establishes the scheduling carriers and basic reductions for the QPTAS of
Syamantak Das and Andreas Wiese, *"A simpler QPTAS for scheduling jobs with precedence
constraints"* (`arXiv:2501.09091`, Section 2, `main.tex:270-401`).

We build directly on `Cslib.Algorithms.Lean.Scheduling.Precedence` (`IsFeasible`, `makespan`,
`running`) specialized to unit processing times (`unitProc := fun _ => 1`) and transitive
irreflexive precedence orders (`IsStrictOrder J prec`).

## Main definitions

* `unitProc`: unit processing time function `fun _ => 1`.
* `TimeInterval`: half-open discrete time interval `[lo, hi)`.
* `IsFeasibleOn`: feasibility of a partial schedule restricted to a job subset `S` and interval `I`.
* `optMakespan`: optimal makespan of a finite unit-time precedence-constrained instance.
* `reinsertOne`, `reinsertAll`: greedy insertion of discarded jobs by opening empty unit slots
  (Section 2, `main.tex:386-400`).
* `PadJob`, `padPrec`: power-of-two makespan padding via a terminal dummy chain
  (Section 2, `main.tex:274-278`).

## Main results

* `isFeasible_unit_iff`: slot-based characterization of unit-time feasibility.
* `exists_optMakespan`, `optMakespan_le`, `card_le_mul_optMakespan`, `optMakespan_le_card`:
  existence and basic bounds for `optMakespan`.
* `isFeasible_reinsertAll`: reinserting `J_disc` increases makespan by at most `#J_disc`.
* `optMakespan_padPrec`, `makespan_restrict_pad_le`: padding `T` to a power of two turns any
  `(1 + δ)`-approximate schedule into a `(1 + 2δ)`-approximate schedule of the original instance.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

/-! ### Unit-time scheduling primitives -/

/-- Unit processing time function `p_j = 1` for every job `j`. -/
@[expose] def unitProc {J : Type*} : J → ℕ := fun _ => 1

/-- Under unit processing times, `makespan unitProc s ≤ T` iff every job satisfies `s j + 1 ≤ T`. -/
theorem makespan_unit_le_iff {J : Type*} [Fintype J] {s : J → ℕ} {T : ℕ} :
    makespan (unitProc (J := J)) s ≤ T ↔ ∀ j, s j + 1 ≤ T :=
  makespan_le_iff

/-- Under unit processing times, every job finishes at or before `makespan unitProc s`. -/
theorem le_makespan_unit {J : Type*} [Fintype J] (s : J → ℕ) (j : J) :
    s j + 1 ≤ makespan (unitProc (J := J)) s :=
  le_makespan unitProc s j

/-- Under unit processing times, job `j` runs at slot `t` iff its start time equals `t`. -/
theorem mem_running_unit {J : Type*} [Fintype J] {s : J → ℕ} {t : ℕ} {j : J} :
    j ∈ running (unitProc (J := J)) s t ↔ s j = t := by
  rw [mem_running, unitProc]
  omega

/-- Under unit processing times, `running` at slot `t` is the preimage `{j | s j = t}`. -/
theorem running_unit_eq_filter {J : Type*} [Fintype J] {s : J → ℕ} {t : ℕ} :
    running (unitProc (J := J)) s t = univ.filter (fun j => s j = t) := by
  ext j
  simp [mem_running_unit]

/-- Characterization of unit-time schedule feasibility: strict precedence (`s i < s j`) and
at most `m` jobs per time slot. -/
theorem isFeasible_unit_iff {J : Type*} [Fintype J] {m : ℕ} {prec : J → J → Prop} {s : J → ℕ} :
    IsFeasible m prec unitProc s ↔
      (∀ i j, prec i j → s i + 1 ≤ s j) ∧ ∀ t, #(univ.filter fun j => s j = t) ≤ m := by
  constructor
  · intro h
    refine ⟨h.prec_le, fun t => ?_⟩
    rw [← running_unit_eq_filter]
    exact h.card_running_le t
  · intro ⟨hprec, hcap⟩
    refine ⟨hprec, fun t => ?_⟩
    rw [running_unit_eq_filter]
    exact hcap t

/-- Every finite strict partial order is well-founded. -/
private theorem wellFounded_of_isStrictOrder {J : Type*} [Finite J] {prec : J → J → Prop}
    (hord : IsStrictOrder J prec) : WellFounded prec :=
  Finite.wellFounded_of_trans_of_irrefl prec

/-- A unit-time schedule on `m ≥ 1` machines for a finite strict partial order always exists. -/
theorem exists_isFeasible_unit {J : Type*} [Fintype J] {m : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} (hord : IsStrictOrder J prec) :
    ∃ s : J → ℕ, IsFeasible m prec unitProc s := by
  obtain ⟨s, hs⟩ := exists_isGreedy m hm prec (wellFounded_of_isStrictOrder hord)
    unitProc (fun _ => Nat.one_pos)
  exact ⟨s, hs.toIsFeasible⟩

/-- Optimal makespan of a finite unit-time precedence-constrained instance on `m` machines. -/
noncomputable def optMakespan {J : Type*} [Fintype J] (m : ℕ) (prec : J → J → Prop) : ℕ :=
  sInf {T : ℕ | ∃ s : J → ℕ, IsFeasible m prec unitProc s ∧ makespan unitProc s = T}

/-- The optimal makespan is attained by some feasible schedule whenever `m > 0` and `prec` is
a strict partial order. -/
theorem exists_optMakespan {J : Type*} [Fintype J] {m : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} (hord : IsStrictOrder J prec) :
    ∃ s : J → ℕ, IsFeasible m prec unitProc s ∧
      makespan unitProc s = optMakespan m prec := by
  obtain ⟨s₀, hs₀⟩ := exists_isFeasible_unit hm hord
  exact Nat.sInf_mem
    (s := {T : ℕ | ∃ s : J → ℕ, IsFeasible m prec unitProc s ∧ makespan unitProc s = T})
    ⟨makespan unitProc s₀, s₀, hs₀, rfl⟩

/-- Every feasible schedule has makespan at least `optMakespan`. -/
theorem optMakespan_le {J : Type*} [Fintype J] {m : ℕ} {prec : J → J → Prop} {s : J → ℕ}
    (hs : IsFeasible m prec unitProc s) :
    optMakespan m prec ≤ makespan unitProc s :=
  Nat.sInf_le ⟨s, hs, rfl⟩

/-- Work lower bound: for any feasible unit-time schedule, `|J| ≤ m * makespan`. -/
theorem card_le_mul_makespan {J : Type*} [Fintype J] {m : ℕ} {prec : J → J → Prop} {s : J → ℕ}
    (hs : IsFeasible m prec unitProc s) :
    Fintype.card J ≤ m * makespan unitProc s := by
  have h := hs.sum_le_mul_makespan
  simpa [unitProc] using h

/-- Work lower bound on the optimal makespan: `|J| ≤ m * optMakespan`. -/
theorem card_le_mul_optMakespan {J : Type*} [Fintype J] {m : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} (hord : IsStrictOrder J prec) :
    Fintype.card J ≤ m * optMakespan m prec := by
  obtain ⟨s, hs, hopt⟩ := exists_optMakespan hm hord
  rw [← hopt]
  exact card_le_mul_makespan hs

/-- A feasible unit-time schedule with `makespan ≤ |J|` always exists (e.g. a greedy schedule). -/
theorem optMakespan_le_card {J : Type*} [Fintype J] {m : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} (hord : IsStrictOrder J prec) :
    optMakespan m prec ≤ Fintype.card J := by
  classical
  obtain ⟨s, hs⟩ := exists_isGreedy m hm prec (wellFounded_of_isStrictOrder hord)
    unitProc (fun _ => Nat.one_pos)
  have hle : optMakespan m prec ≤ makespan unitProc s := optMakespan_le hs.toIsFeasible
  obtain ⟨c, hc, hbound⟩ := hs.exists_chain (wellFounded_of_isStrictOrder hord)
  have hnodup : c.Nodup := (List.isChain_iff_pairwise.mp hc).nodup
  have hclen : c.length ≤ Fintype.card J := by
    calc c.length = c.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Fintype.card J := Finset.card_le_univ _
  have hcsum : (c.map unitProc).sum = c.length := by
    have haux : ∀ l : List J, (l.map unitProc).sum = l.length := fun l => by
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, ih]
        simp only [unitProc]
        omega
    exact haux c
  have hsum : ∑ _j : J, unitProc _j = Fintype.card J := by
    simp [unitProc]
  rw [hsum, hcsum] at hbound
  have hmle : m * makespan unitProc s ≤ m * Fintype.card J := by
    calc m * makespan unitProc s ≤ Fintype.card J + (m - 1) * c.length := hbound
      _ ≤ Fintype.card J + (m - 1) * Fintype.card J := by gcongr
      _ = m * Fintype.card J := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            ring
  exact hle.trans (Nat.le_of_mul_le_mul_left hmle hm)

/-- On a nonempty job set, the optimal makespan is positive. -/
theorem optMakespan_pos {J : Type*} [Fintype J] [Nonempty J] {m : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} (hord : IsStrictOrder J prec) :
    0 < optMakespan m prec := by
  have h := card_le_mul_optMakespan hm hord
  have hc : 0 < Fintype.card J := Fintype.card_pos
  rcases Nat.eq_zero_or_pos (optMakespan m prec) with h0 | hpos
  · simp [h0] at h
  · exact hpos

/-! ### Half-open discrete time intervals -/

/-- A half-open discrete time interval `[lo, hi)` of unit time slots. -/
@[ext]
structure TimeInterval where
  /-- Left endpoint (inclusive). -/
  lo : ℕ
  /-- Right endpoint (exclusive). -/
  hi : ℕ
  deriving DecidableEq, Repr

namespace TimeInterval

/-- Number of unit time slots in `[lo, hi)`. -/
@[expose] def len (I : TimeInterval) : ℕ := I.hi - I.lo

/-- Length of a constructed interval `⟨lo, hi⟩`. -/
theorem len_mk (lo hi : ℕ) : (TimeInterval.mk lo hi).len = hi - lo := rfl

/-- Length of an interval `[lo, lo + d)` equals `d`. -/
theorem len_add (lo d : ℕ) : (TimeInterval.mk lo (lo + d)).len = d :=
  Nat.add_sub_cancel_left lo d

/-- For any non-inverted interval `I.lo ≤ I.hi`, `I.lo + I.len = I.hi`. -/
theorem lo_add_len {I : TimeInterval} (h : I.lo ≤ I.hi) : I.lo + I.len = I.hi := by
  unfold len; omega

/-- Length upper-bound characterization `I.len ≤ k ↔ I.hi ≤ I.lo + k`. -/
theorem len_le_iff {I : TimeInterval} {k : ℕ} : I.len ≤ k ↔ I.hi ≤ I.lo + k := by
  unfold len; omega

/-- Monotonicity of interval length under subinterval containment. -/
theorem len_mono {I J : TimeInterval} (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) :
    I.len ≤ J.len := by
  unfold len; omega

/-- The finite set of time slots contained in `I`. -/
@[expose] def toFinset (I : TimeInterval) : Finset ℕ := Finset.Ico I.lo I.hi

/-- Slot membership predicate `I.lo ≤ t ∧ t < I.hi`. -/
@[expose] def contains (I : TimeInterval) (t : ℕ) : Prop := I.lo ≤ t ∧ t < I.hi

/-- Membership characterization for half-open intervals. -/
theorem contains_iff {I : TimeInterval} {t : ℕ} :
    I.contains t ↔ I.lo ≤ t ∧ t < I.hi := Iff.rfl

instance (I : TimeInterval) (t : ℕ) : Decidable (I.contains t) :=
  inferInstanceAs (Decidable (I.lo ≤ t ∧ t < I.hi))

/-- Membership in `I.toFinset` matches `I.contains`. -/
@[simp] theorem mem_toFinset {I : TimeInterval} {t : ℕ} :
    t ∈ I.toFinset ↔ I.contains t := by
  simp [toFinset, contains]

/-- Cardinality of `I.toFinset` equals `I.len`. -/
@[simp] theorem card_toFinset (I : TimeInterval) : #I.toFinset = I.len := by
  cases I
  simp [toFinset, len]

/-- Inclusion of half-open intervals when `I₁` is nonempty (`lo < hi`). -/
theorem toFinset_subset_iff {I₁ I₂ : TimeInterval} (h₁ : I₁.lo < I₁.hi) :
    I₁.toFinset ⊆ I₂.toFinset ↔ I₂.lo ≤ I₁.lo ∧ I₁.hi ≤ I₂.hi := by
  simp only [toFinset, Finset.subset_iff, Finset.mem_Ico]
  constructor
  · intro h
    have hlo := h (show I₁.lo ≤ I₁.lo ∧ I₁.lo < I₁.hi by omega)
    have hhi := h (show I₁.lo ≤ I₁.hi - 1 ∧ I₁.hi - 1 < I₁.hi by omega)
    omega
  · intro ⟨hlo, hhi⟩ t ⟨ht1, ht2⟩
    omega

end TimeInterval

/-! ### Partial schedules on subsets and subintervals -/

/-- Feasibility of a partial unit-time schedule on a job subset `S` inside a time interval `I`:
every job in `S` runs at a slot in `I`, precedences between jobs in `S` hold strictly, and at
most `m` jobs of `S` run in any single time slot. -/
structure IsFeasibleOn {J : Type*} (m : ℕ) (prec : J → J → Prop)
    (I : TimeInterval) (S : Finset J) (s : J → ℕ) : Prop where
  /-- Every scheduled job lies inside `I`. -/
  slot_mem : ∀ j ∈ S, I.contains (s j)
  /-- Precedence constraints hold among scheduled jobs. -/
  prec_le : ∀ i ∈ S, ∀ j ∈ S, prec i j → s i + 1 ≤ s j
  /-- Machine capacity `m` holds at every time slot. -/
  card_le : ∀ t, #(S.filter fun j => s j = t) ≤ m

/-- The total number of jobs scheduled by a feasible partial schedule on `I` is at most
`m * I.len`. -/
theorem IsFeasibleOn.card_le_mul_len {J : Type*} {m : ℕ}
    {prec : J → J → Prop} {I : TimeInterval} {S : Finset J} {s : J → ℕ}
    (hf : IsFeasibleOn m prec I S s) :
    #S ≤ m * I.len := by
  classical
  have hpart : #S = ∑ t ∈ I.toFinset, #(S.filter fun j => s j = t) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, TimeInterval.mem_toFinset]
      constructor
      · intro hj
        exact ⟨s j, hf.slot_mem j hj, hj, rfl⟩
      · rintro ⟨_, _, hj, _⟩
        exact hj
    · intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
      simp only [Finset.mem_filter] at hj₁ hj₂
      exact hne (hj₁.2.symm.trans hj₂.2)
  calc #S = ∑ t ∈ I.toFinset, #(S.filter fun j => s j = t) := hpart
    _ ≤ ∑ _t ∈ I.toFinset, m := Finset.sum_le_sum fun t _ => hf.card_le t
    _ = m * I.len := by simp [mul_comm]

/-- A full feasible schedule on `univ` with `makespan ≤ T` gives a feasible partial schedule
on `[0, T)` for any subset `S`. -/
theorem isFeasibleOn_of_isFeasible {J : Type*} [Fintype J] {m T : ℕ}
    {prec : J → J → Prop} {s : J → ℕ}
    (hs : IsFeasible m prec unitProc s) (hT : makespan unitProc s ≤ T) (S : Finset J) :
    IsFeasibleOn m prec ⟨0, T⟩ S s where
  slot_mem j _ := by
    have hlt := (makespan_le_iff.mp hT) j
    simp only [unitProc] at hlt
    simp only [TimeInterval.contains]
    omega
  prec_le i _ j _ hij := hs.prec_le i j hij
  card_le t := by
    calc #(S.filter fun j => s j = t)
        ≤ #(univ.filter fun j => s j = t) :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
      _ ≤ m := (isFeasible_unit_iff.mp hs).2 t

/-- A feasible partial schedule on `univ` inside `[0, T)` is a full feasible schedule with
makespan at most `T`. -/
theorem isFeasible_of_isFeasibleOn_univ {J : Type*} [Fintype J] {m T : ℕ}
    {prec : J → J → Prop} {s : J → ℕ}
    (hf : IsFeasibleOn m prec ⟨0, T⟩ univ s) :
    IsFeasible m prec unitProc s ∧ makespan unitProc s ≤ T := by
  refine ⟨isFeasible_unit_iff.mpr ⟨fun i j hij => hf.prec_le i (mem_univ i) j (mem_univ j) hij,
    hf.card_le⟩, makespan_le_iff.mpr fun j => ?_⟩
  have hj := hf.slot_mem j (mem_univ j)
  simp only [TimeInterval.contains] at hj
  simp only [unitProc]
  omega

/-! ### Greedy reinsertion of discarded jobs (Section 2, `main.tex:386-400`) -/

section Reinsertion

/-- Insertion time for a discarded job `j` relative to an already-scheduled subset `S`: the
earliest slot `t` at which every predecessor of `j` in `S` has finished. -/
def insertionSlot {J : Type*} (prec : J → J → Prop) [DecidableRel prec]
    (S : Finset J) (s : J → ℕ) (j : J) : ℕ :=
  (S.filter fun u => prec u j).sup (fun u => s u + 1)

/-- Insert a single job `j` at slot `t := insertionSlot prec S s j`, shifting all jobs
currently at slots `≥ t` one unit to the right. -/
def reinsertOne {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    (S : Finset J) (s : J → ℕ) (j : J) : J → ℕ :=
  let t := insertionSlot prec S s j
  fun x => if x = j then t else if t ≤ s x then s x + 1 else s x

/-- Every predecessor `u ∈ S` of `j` completes by `insertionSlot`. -/
theorem slot_add_one_le_insertionSlot {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {S : Finset J} {s : J → ℕ} {u j : J} (hu : u ∈ S) (huj : prec u j) :
    s u + 1 ≤ insertionSlot prec S s j :=
  Finset.le_sup (f := fun x => s x + 1) (Finset.mem_filter.mpr ⟨hu, huj⟩)

/-- By transitivity of `prec`, every successor `v ∈ S` of `j` starts at or after
`insertionSlot`. -/
theorem insertionSlot_le_of_prec {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    (htrans : IsTrans J prec) {m T : ℕ} {S : Finset J} {s : J → ℕ}
    (hf : IsFeasibleOn m prec ⟨0, T⟩ S s) {j v : J} (hv : v ∈ S) (hjv : prec j v) :
    insertionSlot prec S s j ≤ s v := by
  unfold insertionSlot
  rw [Finset.sup_le_iff]
  intro u hu
  rw [Finset.mem_filter] at hu
  exact hf.prec_le u hu.1 v hv (htrans.trans u j v hu.2 hjv)

/-- `insertionSlot` is at most `T` when all jobs of `S` run in `[0, T)`. -/
theorem insertionSlot_le_hi {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {m T : ℕ} {S : Finset J} {s : J → ℕ}
    (hf : IsFeasibleOn m prec ⟨0, T⟩ S s) (j : J) :
    insertionSlot prec S s j ≤ T := by
  unfold insertionSlot
  rw [Finset.sup_le_iff]
  intro u hu
  have huT := hf.slot_mem u (Finset.mem_filter.mp hu).1
  simp only [TimeInterval.contains] at huT
  omega

/-- Inserting one job `j ∉ S` via `reinsertOne` preserves feasibility on `insert j S` and
increases the horizon by at most `1`. -/
theorem isFeasibleOn_reinsertOne {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] (hord : IsStrictOrder J prec) {m T : ℕ} (hm : 0 < m)
    {S : Finset J} {s : J → ℕ} (hf : IsFeasibleOn m prec ⟨0, T⟩ S s)
    {j : J} (hj : j ∉ S) :
    IsFeasibleOn m prec ⟨0, T + 1⟩ (insert j S) (reinsertOne prec S s j) := by
  have htT : insertionSlot prec S s j ≤ T := insertionSlot_le_hi hf j
  have htrans : IsTrans J prec := hord.toIsTrans
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [reinsertOne, TimeInterval.contains]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp only [↓reduceIte]; omega
    · have hxj : x ≠ j := fun h => hj (h ▸ hxS)
      have hxT := hf.slot_mem x hxS
      simp only [TimeInterval.contains] at hxT
      simp only [hxj, ↓reduceIte]
      split_ifs <;> omega
  · intro u hu v hv huv
    simp only [reinsertOne]
    rcases Finset.mem_insert.mp hu with rfl | huS <;>
      rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact absurd huv (hord.irrefl _)
    · have hvj : v ≠ u := fun h => hj (h ▸ hvS)
      have htv : insertionSlot prec S s u ≤ s v := insertionSlot_le_of_prec htrans hf hvS huv
      simp only [↓reduceIte, hvj, htv]
      omega
    · have huj : u ≠ v := fun h => hj (h ▸ huS)
      have hut : s u + 1 ≤ insertionSlot prec S s v := slot_add_one_le_insertionSlot huS huv
      have hnot : ¬ insertionSlot prec S s v ≤ s u := by omega
      simp only [huj, ↓reduceIte, hnot]
      exact hut
    · have huj : u ≠ j := fun h => hj (h ▸ huS)
      have hvj : v ≠ j := fun h => hj (h ▸ hvS)
      have hprec := hf.prec_le u huS v hvS huv
      simp only [huj, hvj, ↓reduceIte]
      split_ifs <;> omega
  · intro slot
    set t := insertionSlot prec S s j
    by_cases hslot : slot = t
    · subst hslot
      have hsub : ((insert j S).filter fun x => reinsertOne prec S s j x = t) ⊆ {j} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_singleton]
        by_contra hxj
        have hxeq : reinsertOne prec S s j x = t := hx.2
        simp only [reinsertOne, hxj, ↓reduceIte] at hxeq
        split_ifs at hxeq <;> omega
      calc #((insert j S).filter fun x => reinsertOne prec S s j x = t)
          ≤ #({j} : Finset J) := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton j
        _ ≤ m := hm
    · by_cases hlt : slot < t
      · have hsub : ((insert j S).filter fun x => reinsertOne prec S s j x = slot) ⊆
            S.filter fun x => s x = slot := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          have hxeq : reinsertOne prec S s j x = slot := hx.2
          rcases Finset.mem_insert.mp hx.1 with rfl | hxS
          · simp only [reinsertOne, ↓reduceIte] at hxeq; omega
          · have hxj : x ≠ j := fun h => hj (h ▸ hxS)
            simp only [reinsertOne, hxj, ↓reduceIte] at hxeq
            split_ifs at hxeq
            · omega
            · exact ⟨hxS, hxeq⟩
        exact (Finset.card_le_card hsub).trans (hf.card_le slot)
      · have hsub : ((insert j S).filter fun x => reinsertOne prec S s j x = slot) ⊆
            S.filter fun x => s x = slot - 1 := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          have hxeq : reinsertOne prec S s j x = slot := hx.2
          rcases Finset.mem_insert.mp hx.1 with rfl | hxS
          · simp only [reinsertOne, ↓reduceIte] at hxeq; omega
          · have hxj : x ≠ j := fun h => hj (h ▸ hxS)
            simp only [reinsertOne, hxj, ↓reduceIte] at hxeq
            split_ifs at hxeq
            · exact ⟨hxS, by omega⟩
            · omega
        exact (Finset.card_le_card hsub).trans (hf.card_le (slot - 1))

/-- Iteratively reinsert a list of discarded jobs into a partial schedule `(S, s)`. -/
def reinsertList {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec] :
    List J → Finset J → (J → ℕ) → J → ℕ
  | [], _, s => s
  | j :: rest, S, s =>
    if j ∈ S then reinsertList prec rest S s
    else reinsertList prec rest (insert j S) (reinsertOne prec S s j)

/-- Feasibility and makespan bound for `reinsertList`. -/
theorem isFeasibleOn_reinsertList {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] (hord : IsStrictOrder J prec) {m : ℕ} (hm : 0 < m) :
    ∀ (L : List J) {T : ℕ} {S : Finset J} {s : J → ℕ},
      IsFeasibleOn m prec ⟨0, T⟩ S s →
      IsFeasibleOn m prec ⟨0, T + L.length⟩ (S ∪ L.toFinset)
        (reinsertList prec L S s)
  | [], T, S, s, hf => by simpa [reinsertList] using hf
  | j :: rest, T, S, s, hf => by
    simp only [reinsertList, List.length_cons, List.toFinset_cons]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      have hU : S ∪ insert j rest.toFinset = S ∪ rest.toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl hj
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      rw [hU]
      have hih := isFeasibleOn_reinsertList hord hm rest hf
      refine ⟨fun x hx => ?_, hih.prec_le, hih.card_le⟩
      have hmem := hih.slot_mem x hx
      simp only [TimeInterval.contains] at hmem ⊢
      omega
    · simp only [hj, ↓reduceIte]
      have hstep := isFeasibleOn_reinsertOne hord hm hf hj
      have hih := isFeasibleOn_reinsertList hord hm rest hstep
      have hU : S ∪ insert j rest.toFinset = insert j S ∪ rest.toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hT : T + (rest.length + 1) = T + 1 + rest.length := by omega
      rw [hU, hT]
      exact hih

/-- Deterministic reinsertion of all jobs in `univ \ S`, given a linear order on `J` for sorting
the discarded jobs into a canonical list. -/
def reinsertAll {J : Type*} [Fintype J] [LinearOrder J]
    (prec : J → J → Prop) [DecidableRel prec]
    (S : Finset J) (s : J → ℕ) : J → ℕ :=
  reinsertList prec ((univ \ S).sort (· ≤ ·)) S s

/-- Reinserting all discarded jobs `univ \ S` into a feasible partial schedule on `[0, T)`
produces a full feasible schedule on `J` with makespan at most `T + #(univ \ S)`. -/
theorem isFeasible_reinsertAll {J : Type*} [Fintype J] [LinearOrder J]
    {prec : J → J → Prop} [DecidableRel prec]
    (hord : IsStrictOrder J prec) {m T : ℕ} (hm : 0 < m)
    {S : Finset J} {s : J → ℕ} (hf : IsFeasibleOn m prec ⟨0, T⟩ S s) :
    IsFeasible m prec unitProc (reinsertAll prec S s) ∧
      makespan unitProc (reinsertAll prec S s) ≤ T + #(univ \ S) := by
  set L := (univ \ S).sort (· ≤ ·)
  have hlen : L.length = #(univ \ S) := Finset.length_sort (· ≤ ·)
  have hto : L.toFinset = univ \ S := by
    ext x
    simp [L]
  have huniv : S ∪ L.toFinset = univ := by
    rw [hto]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  have hres := isFeasibleOn_reinsertList hord hm L hf
  rw [huniv, hlen] at hres
  exact isFeasible_of_isFeasibleOn_univ hres

end Reinsertion

/-! ### Power-of-two makespan padding reduction (Section 2, `main.tex:274-278`) -/

section PowerOfTwoPadding

/-- Padded job type: original jobs `J` together with `d` terminal dummy jobs `Fin d`. -/
abbrev PadJob (J : Type*) (d : ℕ) := J ⊕ Fin d

/-- Precedence relation on `PadJob J d`: original precedences inside `J`, every original job
precedes every dummy job, and the dummy jobs form a linear chain `0 ≺ 1 ≺ ... ≺ d - 1`. -/
@[expose] def padPrec {J : Type*} (prec : J → J → Prop) (d : ℕ) :
    PadJob J d → PadJob J d → Prop
  | .inl i, .inl j => prec i j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a.val < b.val

instance {J : Type*} (prec : J → J → Prop) [DecidableRel prec] (d : ℕ) :
    DecidableRel (padPrec prec d)
  | .inl i, .inl j => inferInstanceAs (Decidable (prec i j))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isFalse id
  | .inr a, .inr b => inferInstanceAs (Decidable (a.val < b.val))

/-- If `prec` is a strict partial order on `J`, then `padPrec prec d` is a strict partial order
on `PadJob J d`. -/
theorem isStrictOrder_padPrec {J : Type*} {prec : J → J → Prop}
    (hord : IsStrictOrder J prec) (d : ℕ) :
    IsStrictOrder (PadJob J d) (padPrec prec d) := by
  have hirr : Std.Irrefl (padPrec prec d) := ⟨by
    rintro (j | a)
    · exact hord.irrefl j
    · exact Nat.lt_irrefl a.val⟩
  have htrans : IsTrans (PadJob J d) (padPrec prec d) := ⟨by
    rintro (i | a) (j | b) (k | c) h1 h2
    · exact hord.trans i j k h1 h2
    · simp [padPrec]
    · cases h2
    · simp [padPrec]
    · cases h1
    · cases h1
    · cases h2
    · exact Nat.lt_trans h1 h2⟩
  exact ⟨⟩

/-- Restricting any feasible schedule of the padded instance to original jobs `J` is feasible
and finishes at least `d` slots before the padded makespan. -/
theorem restrict_padSchedule {J : Type*} [Fintype J] {m d : ℕ}
    {prec : J → J → Prop} {s' : PadJob J d → ℕ}
    (hs' : IsFeasible m (padPrec prec d) unitProc s') :
    IsFeasible m prec unitProc (fun j => s' (.inl j)) ∧
      makespan unitProc (fun j => s' (.inl j)) + d ≤ makespan unitProc s' := by
  have hf' := isFeasible_unit_iff.mp hs'
  have hfeas : IsFeasible m prec unitProc (fun j => s' (.inl j)) := by
    rw [isFeasible_unit_iff]
    refine ⟨fun i j hij => hf'.1 (.inl i) (.inl j) hij, fun t => ?_⟩
    have hcard : #(univ.filter fun j : J => s' (.inl j) = t) ≤
        #(univ.filter fun x : PadJob J d => s' x = t) := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro a _ b _ hab
        exact Sum.inl.inj hab
    exact hcard.trans (hf'.2 t)
  refine ⟨hfeas, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.add_zero, makespan_le_iff, unitProc]
    intro j
    exact le_makespan unitProc s' (.inl j)
  · have hchain : ∀ k (hk : k < d),
        makespan unitProc (fun j => s' (.inl j)) + k ≤ s' (.inr ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [Nat.add_zero, makespan_le_iff, unitProc]
        intro j
        exact hf'.1 (.inl j) (.inr ⟨0, hk⟩) trivial
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.lt_of_succ_lt hk)
        have hstep := hf'.1 (.inr ⟨k, Nat.lt_of_succ_lt hk⟩) (.inr ⟨k + 1, hk⟩) (Nat.lt_succ_self k)
        omega
    have hlast := hchain (d - 1) (Nat.sub_lt hd Nat.one_pos)
    have hmk := le_makespan unitProc s' (.inr ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    simp only [unitProc] at hmk
    omega

/-- Extending any feasible schedule `s` of `J` with makespan `T` by appending the dummy chain
at slots `T, T + 1, ..., T + d - 1` yields a feasible schedule of `PadJob J d` with makespan
at most `T + d`. -/
theorem extend_padSchedule {J : Type*} [Fintype J] {m d : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} {s : J → ℕ}
    (hs : IsFeasible m prec unitProc s) :
    let s' : PadJob J d → ℕ := fun
      | .inl j => s j
      | .inr a => makespan unitProc s + a.val
    IsFeasible m (padPrec prec d) unitProc s' ∧
      makespan unitProc s' ≤ makespan unitProc s + d := by
  intro s'
  have hf := isFeasible_unit_iff.mp hs
  refine ⟨isFeasible_unit_iff.mpr ⟨?_, ?_⟩, makespan_le_iff.mpr ?_⟩
  · rintro (i | a) (j | b) hij
    · exact hf.1 i j hij
    · have hle := le_makespan unitProc s i
      simp only [unitProc] at hle
      simp only [s']
      omega
    · cases hij
    · simp only [s', padPrec] at hij ⊢
      omega
  · intro t
    by_cases ht : t < makespan unitProc s
    · have hneJ : Nonempty J := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have h0 : makespan unitProc s ≤ 0 :=
          makespan_le_iff.mpr fun j => (IsEmpty.false j).elim
        omega
      have hcard : #(univ.filter fun x : PadJob J d => s' x = t) ≤
          #(univ.filter fun j : J => s j = t) := by
        refine Finset.card_le_card_of_injOn
          (fun x => match x with | .inl j => j | .inr _ => Classical.choice hneJ) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          cases x with
          | inl j => exact hx
          | inr a => simp only [s'] at hx; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          cases x₁ with
          | inl j₁ =>
            cases x₂ with
            | inl j₂ => exact congrArg Sum.inl heq
            | inr a₂ => simp only [s'] at hx₂; omega
          | inr a₁ => simp only [s'] at hx₁; omega
      exact hcard.trans (hf.2 t)
    · have hsub : (univ.filter fun x : PadJob J d => s' x = t).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        cases x₁ with
        | inl j₁ =>
          have := le_makespan unitProc s j₁
          simp only [unitProc] at this
          simp only [s'] at hx₁
          omega
        | inr a₁ =>
          cases x₂ with
          | inl j₂ =>
            have := le_makespan unitProc s j₂
            simp only [unitProc] at this
            simp only [s'] at hx₂
            omega
          | inr a₂ =>
            simp only [s'] at hx₁ hx₂
            exact congrArg Sum.inr (Fin.ext (by omega))
      exact hsub.trans hm
  · rintro (j | a)
    · have := le_makespan unitProc s j
      simp only [unitProc] at this ⊢
      simp only [s']
      omega
    · simp only [s', unitProc]
      omega

/-- Exact optimal makespan of the padded instance: `optMakespan m (padPrec prec d) =
optMakespan m prec + d`. -/
theorem optMakespan_padPrec {J : Type*} [Fintype J] {m : ℕ} (hm : 0 < m)
    {prec : J → J → Prop} (hord : IsStrictOrder J prec) (d : ℕ) :
    optMakespan m (padPrec prec d) = optMakespan m prec + d := by
  apply le_antisymm
  · obtain ⟨s, hs, hopt⟩ := exists_optMakespan hm hord
    obtain ⟨hs', hmk'⟩ := extend_padSchedule (d := d) hm hs
    exact (optMakespan_le hs').trans (hmk'.trans_eq (by rw [hopt]))
  · obtain ⟨s', hs', hopt'⟩ := exists_optMakespan hm (isStrictOrder_padPrec hord d)
    obtain ⟨hs, hmk⟩ := restrict_padSchedule hs'
    rw [hopt'] at hmk
    have hle := optMakespan_le hs
    omega

/-- Power-of-two ceiling `2 ^ Nat.clog 2 T`: satisfies `T ≤ nextPowTwo T < 2 * T` for `T > 0`. -/
@[expose] def nextPowTwo (T : ℕ) : ℕ := 2 ^ Nat.clog 2 T

/-- `T ≤ nextPowTwo T`. -/
theorem le_nextPowTwo (T : ℕ) : T ≤ nextPowTwo T :=
  Nat.le_pow_clog (by decide : 1 < 2) T

/-- For `T > 0`, `nextPowTwo T < 2 * T` (hence `nextPowTwo T ≤ 2 * T`). -/
theorem nextPowTwo_lt_two_mul {T : ℕ} (hT : 0 < T) : nextPowTwo T < 2 * T := by
  unfold nextPowTwo
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hT)) with rfl | h1
  · norm_num
  · have hpos : 0 < Nat.clog 2 T := Nat.clog_pos (by decide : 1 < 2) h1
    have hlt : 2 ^ (Nat.clog 2 T - 1) < T :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hpos Nat.one_pos)
    have hpow : 2 ^ Nat.clog 2 T = 2 * 2 ^ (Nat.clog 2 T - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- Section 2 padding guarantee (`main.tex:274-278`): if `T' = nextPowTwo T` where
`T = optMakespan m prec > 0`, and `s'` is a feasible schedule of the padded instance with
makespan `≤ (1 + δ) * T'`, then restricting `s'` to `J` yields a feasible schedule with
makespan `≤ (1 + 2 * δ) * T`. -/
theorem makespan_restrict_pad_le {J : Type*} [Fintype J] {m : ℕ}
    {prec : J → J → Prop} {δ : ℝ} (hδ : 0 ≤ δ)
    (hTpos : 0 < optMakespan m prec)
    {s' : PadJob J (nextPowTwo (optMakespan m prec) - optMakespan m prec) → ℕ}
    (hs' : IsFeasible m (padPrec prec (nextPowTwo (optMakespan m prec) - optMakespan m prec))
      unitProc s')
    (happrox : (makespan unitProc s' : ℝ) ≤
      (1 + δ) * (nextPowTwo (optMakespan m prec) : ℝ)) :
    IsFeasible m prec unitProc (fun j => s' (.inl j)) ∧
      (makespan unitProc (fun j => s' (.inl j)) : ℝ) ≤
        (1 + 2 * δ) * (optMakespan m prec : ℝ) := by
  have hle : optMakespan m prec ≤ nextPowTwo (optMakespan m prec) := le_nextPowTwo _
  have hlt : nextPowTwo (optMakespan m prec) < 2 * optMakespan m prec :=
    nextPowTwo_lt_two_mul hTpos
  obtain ⟨hfeas, hmk⟩ := restrict_padSchedule hs'
  refine ⟨hfeas, ?_⟩
  have hmkR : (makespan unitProc (fun j => s' (.inl j)) : ℝ) +
      ((nextPowTwo (optMakespan m prec) - optMakespan m prec : ℕ) : ℝ) ≤
      (makespan unitProc s' : ℝ) := by exact_mod_cast hmk
  have hsubR : ((nextPowTwo (optMakespan m prec) - optMakespan m prec : ℕ) : ℝ) =
      (nextPowTwo (optMakespan m prec) : ℝ) - (optMakespan m prec : ℝ) := Nat.cast_sub hle
  have hltR : (nextPowTwo (optMakespan m prec) : ℝ) ≤ 2 * (optMakespan m prec : ℝ) := by
    exact_mod_cast hlt.le
  rw [hsubR] at hmkR
  nlinarith

end PowerOfTwoPadding

end Papers.arxiv_2501_09091
