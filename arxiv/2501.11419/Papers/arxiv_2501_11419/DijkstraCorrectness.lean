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

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2501_11419.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Unidirectional Dijkstra Correctness (Kaufman–Smith Theorem 4, Lemma 5, and Theorem 7)

Formalizes the unidirectional Dijkstra state machine, path reconstruction, Kaufman–Smith (1993)
correctness on consistent time-dependent networks, and Lightning Network correctness results of
Sections 4–5 of `arXiv:2501.11419`:

- `DijkstraState`, `initDijkstraState`, `extractMinVertex`, and `reconstructWalk`.
- **Algorithm 1'** (Definition 2, `main.tex:238-240`) and **Algorithm 1**
  (`alg:dijkstra_alg`, `main.tex:168-189`), together with their exact step-by-step equivalence
  `alg1Step_eq_alg1PrimeStep` and `alg1_eq_alg1Prime`.
- `TDNInv` and an unconditional proof of **Kaufman–Smith (1993) Theorem 4**
  (`kaufman_smith_tdn_dijkstra_correct`) under standard Lean axioms.
- **Lemma 5** (`thm:uni_correctness`, `main.tex:242-247`): `alg1Prime_ln_correct`.
- **Theorem 7** (`main.tex:258-263`): `alg1_ln_correct`.
-/

public section

namespace Papers.arxiv_2501_11419

open TauCeti

/-! ## Algorithm state, deterministic minimum extraction, and path reconstruction -/

/-- State of Dijkstra's algorithm variants (Algorithms 1', 1, and 2):
`settled` tracks vertices already extracted from the priority queue `Q`, `cost` is the tentative
fee map `c : V → WithTop W`, `parent` is the predecessor map `p : V → Option V`, `done` marks
termination, and `steps` counts extracted vertices (while-loop iterations). -/
@[ext]
structure DijkstraState (V W : Type*) where
  /-- Vertices already popped from the priority queue `Q`. -/
  settled : Finset V
  /-- Current tentative cumulative fee `c(v)` (`⊤` represents `∞`). -/
  cost : V → WithTop W
  /-- Predecessor map `p(v)` for reconstructing a lowest-fee path from `t` in `G^T`. -/
  parent : V → Option V
  /-- Termination flag (`true` once `Q` empties or the stopping condition triggers). -/
  done : Bool
  /-- Number of loop iterations (vertex extractions) performed so far. -/
  steps : ℕ

/-- Initial state of Algorithms 1', 1, and 2 (`main.tex:173-174, 335-336`):
`c(t) = 0`, `c(v) = ∞` for `v ≠ t`, no vertex settled, no parent pointers. -/
def initDijkstraState {V W : Type*} [DecidableEq V] [Zero W] (t : V) : DijkstraState V W where
  settled := ∅
  cost := Function.update (fun _ => ⊤) t 0
  parent := fun _ => none
  done := false
  steps := 0

@[simp]
theorem initDijkstraState_settled {V W : Type*} [DecidableEq V] [Zero W] (t : V) :
    (initDijkstraState (W := W) t).settled = ∅ := by
  rfl

@[simp]
theorem initDijkstraState_cost {V W : Type*} [DecidableEq V] [Zero W] (t : V) :
    (initDijkstraState (W := W) t).cost = Function.update (fun _ => ⊤) t 0 := by
  rfl

@[simp]
theorem initDijkstraState_parent {V W : Type*} [DecidableEq V] [Zero W] (t : V) :
    (initDijkstraState (W := W) t).parent = fun _ => none := by
  rfl

@[simp]
theorem initDijkstraState_done {V W : Type*} [DecidableEq V] [Zero W] (t : V) :
    (initDijkstraState (W := W) t).done = false := by
  rfl

@[simp]
theorem initDijkstraState_steps {V W : Type*} [DecidableEq V] [Zero W] (t : V) :
    (initDijkstraState (W := W) t).steps = 0 := by
  rfl

/-- Deterministic minimum-cost vertex extraction from the frontier
`Q = {v | v ∉ st.settled ∧ st.cost v ≠ ⊤}`, breaking equal-cost ties by the linear order on `V`. -/
noncomputable def extractMinVertex {V W : Type*} [Fintype V] [LinearOrder V] [LinearOrder W]
    (st : DijkstraState V W) : Option V := by
  classical
  let Q : Finset V := Finset.univ.filter fun v => v ∉ st.settled ∧ st.cost v ≠ ⊤
  exact if hQ : Q.Nonempty then
    some (ofLex ((Q.image fun v => toLex (st.cost v, v)).min' (hQ.image _))).2
  else
    none

/-- `extractMinVertex st = none` iff every unsettled vertex currently has cost `⊤`. -/
theorem extractMinVertex_eq_none_iff {V W : Type*} [Fintype V] [LinearOrder V]
    [LinearOrder W] (st : DijkstraState V W) :
    extractMinVertex st = none ↔ ∀ v, v ∉ st.settled → st.cost v = ⊤ := by
  classical
  unfold extractMinVertex
  dsimp only
  split_ifs with hQ
  · simp only [false_iff, not_forall]
    obtain ⟨v, hv⟩ := hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨v, hv.1, hv.2⟩
  · simp only [true_iff]
    intro v hv
    by_contra hne
    exact hQ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hne⟩⟩

/-- When `extractMinVertex st = some u`, `u` is unsettled, has finite cost, and achieves minimum
cost among all unsettled vertices. -/
theorem extractMinVertex_eq_some_spec {V W : Type*} [Fintype V] [LinearOrder V]
    [LinearOrder W] {st : DijkstraState V W} {u : V} (h : extractMinVertex st = some u) :
    u ∉ st.settled ∧ st.cost u ≠ ⊤ ∧ ∀ v, v ∉ st.settled → st.cost u ≤ st.cost v := by
  classical
  unfold extractMinVertex at h
  dsimp only at h
  split_ifs at h with hQ
  · simp only [Option.some.injEq] at h
    set Q : Finset V := Finset.univ.filter fun v => v ∉ st.settled ∧ st.cost v ≠ ⊤
    set m : WithTop W ×ₗ V := (Q.image fun v => toLex (st.cost v, v)).min' (hQ.image _)
    have hm_mem : m ∈ Q.image (fun v => toLex (st.cost v, v)) := Finset.min'_mem _ _
    obtain ⟨w, hwQ, hwm⟩ := Finset.mem_image.mp hm_mem
    have hwu : w = u := by
      have : (ofLex m).2 = u := h
      rw [← hwm] at this
      exact this
    subst hwu
    have hw' := Finset.mem_filter.mp hwQ
    refine ⟨hw'.2.1, hw'.2.2, fun v hv => ?_⟩
    by_cases htop : st.cost v = ⊤
    · rw [htop]; exact le_top
    · have hvQ : v ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, htop⟩
      have hle : m ≤ toLex (st.cost v, v) :=
        Finset.min'_le (Q.image fun x => toLex (st.cost x, x)) (toLex (st.cost v, v))
          (Finset.mem_image_of_mem _ hvQ)
      rw [← hwm] at hle
      rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq

/-- Uniqueness criterion for evaluating `extractMinVertex` on concrete finite states. -/
theorem extractMinVertex_eq_some_of_unique {V W : Type*} [Fintype V] [LinearOrder V]
    [LinearOrder W] {st : DijkstraState V W} {u : V} (hu_not : u ∉ st.settled)
    (hu_fin : st.cost u ≠ ⊤)
    (hstrict : ∀ v, v ∉ st.settled → v ≠ u → st.cost u < st.cost v ∨
      (st.cost u = st.cost v ∧ u < v)) :
    extractMinVertex st = some u := by
  classical
  unfold extractMinVertex
  dsimp only
  set Q : Finset V := Finset.univ.filter fun v => v ∉ st.settled ∧ st.cost v ≠ ⊤
  have huQ : u ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not, hu_fin⟩
  have hQ : Q.Nonempty := ⟨u, huQ⟩
  rw [dite_eq_left hQ]
  congr 1
  set m : WithTop W ×ₗ V := (Q.image fun v => toLex (st.cost v, v)).min' (hQ.image _)
  have hm_mem : m ∈ Q.image (fun v => toLex (st.cost v, v)) := Finset.min'_mem _ _
  obtain ⟨w, hwQ, hwm⟩ := Finset.mem_image.mp hm_mem
  have hle : m ≤ toLex (st.cost u, u) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ huQ)
  rw [← hwm] at hle ⊢
  change w = u
  by_contra hwu
  have hw_not : w ∉ st.settled := (Finset.mem_filter.mp hwQ).2.1
  rcases hstrict w hw_not hwu with hlt | ⟨heq, hult⟩
  · rcases Prod.Lex.le_iff.mp hle with hlt' | ⟨heq', _⟩
    · exact absurd (hlt.trans hlt') (lt_irrefl _)
    · dsimp only [ofLex_toLex] at heq'
      rw [heq'] at hlt
      exact absurd hlt (lt_irrefl _)
  · rcases Prod.Lex.le_iff.mp hle with hlt' | ⟨_, hle'⟩
    · dsimp only [ofLex_toLex] at hlt'
      rw [heq] at hlt'
      exact absurd hlt' (lt_irrefl _)
    · dsimp only [ofLex_toLex] at hle'
      exact not_lt.mpr hle' hult

/-- Reconstruct a directed walk from `t` to `v` in `G'` by following predecessor pointers
`parent` for at most `fuel` steps (`main.tex:166, 172, 334`). -/
noncomputable def reconstructWalk {V : Type*} [DecidableEq V] (G' : Digraph V)
    (parent : V → Option V) (t : V) : ℕ → (v : V) → Option (ArrowWalk G'.AdjHom t v)
  | 0, v => if h : v = t then some (h.symm ▸ ArrowWalk.nil t) else none
  | fuel + 1, v =>
    if h : v = t then some (h.symm ▸ ArrowWalk.nil t)
    else
      match parent v with
      | none => none
      | some u =>
        let _ : Decidable (G'.Adj u v) := Classical.propDecidable _
        if hadj : G'.Adj u v then
          (reconstructWalk G' parent t fuel u).map fun q => q.cons ⟨hadj⟩
        else
          none

/-- Reconstructing from the starting vertex `t` immediately returns the trivial walk. -/
theorem reconstructWalk_self {V : Type*} [DecidableEq V] (G' : Digraph V)
    (parent : V → Option V) (t : V) (fuel : ℕ) :
    reconstructWalk G' parent t fuel t = some (ArrowWalk.nil t) := by
  cases fuel <;> simp [reconstructWalk]

/-- One step of `reconstructWalk` when `v ≠ t`, `parent v = some u`, and `G'.Adj u v`. -/
theorem reconstructWalk_succ_of_ne {V : Type*} [DecidableEq V] (G' : Digraph V)
    (parent : V → Option V) (t : V) (fuel : ℕ) {v u : V} (hvt : v ≠ t)
    (hpu : parent v = some u) (hadj : G'.Adj u v) :
    reconstructWalk G' parent t (fuel + 1) v =
      (reconstructWalk G' parent t fuel u).map fun q => q.cons ⟨hadj⟩ := by
  simp only [reconstructWalk, dite_eq_right hvt, hpu, dite_eq_left hadj]

/-- Changing `parent` outside a closed settled subset `S` does not affect `reconstructWalk` on
vertices of `S`. -/
theorem reconstructWalk_of_settled_parent_congr {V : Type*} [DecidableEq V] {G' : Digraph V}
    {t : V} {S : Finset V} {p₁ p₂ : V → Option V} {rank : V → ℕ}
    (hagree : ∀ v ∈ S, p₁ v = p₂ v)
    (hclosed : ∀ v ∈ S, v ≠ t → ∀ u, p₁ v = some u → u ∈ S ∧ rank u < rank v)
    (fuel : ℕ) :
    ∀ v ∈ S, rank v < fuel →
      reconstructWalk G' p₁ t fuel v = reconstructWalk G' p₂ t fuel v := by
  induction fuel with
  | zero => intro v _ hlt; omega
  | succ fuel ih =>
    intro v hv hlt
    by_cases hvt : v = t
    · subst hvt
      rw [reconstructWalk_self, reconstructWalk_self]
    · cases hp : p₁ v with
      | none =>
        have hp2 : p₂ v = none := (hagree v hv).symm.trans hp
        simp only [reconstructWalk, dite_eq_right hvt, hp, hp2]
      | some u =>
        have hp2 : p₂ v = some u := (hagree v hv).symm.trans hp
        obtain ⟨huS, hru⟩ := hclosed v hv hvt u hp
        by_cases hadj : G'.Adj u v
        · rw [reconstructWalk_succ_of_ne G' p₁ t fuel hvt hp hadj,
            reconstructWalk_succ_of_ne G' p₂ t fuel hvt hp2 hadj,
            ih u huS (by omega)]
        · simp only [reconstructWalk, dite_eq_right hvt, hp, hp2, dite_eq_right hadj]

/-! ## Definitions of Algorithm 1' and Algorithm 1 -/

section Algorithms

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable [LinearOrder W] [AddCommMonoid W]

/-- Single iteration of **Algorithm 1'** (Definition 2, `main.tex:238-240`) on a time-dependent
network `T` with target source `s` and initial amount/departure time `a`. -/
noncomputable def alg1PrimeStep (T : TimeDependentNetwork V W) (s : V) (a : W)
    (st : DijkstraState V W) : DijkstraState V W :=
  if st.done then st
  else
    match extractMinVertex st with
    | none => { st with done := true }
    | some u =>
      if u = s then
        { st with settled := insert u st.settled, done := true, steps := st.steps + 1 }
      else
        match st.cost u with
        | ⊤ => { st with done := true }
        | (du : W) =>
          { settled := insert u st.settled
            cost := fun v' =>
              let _ : Decidable (T.graph.Adj u v' ∧
                (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') :=
                Classical.propDecidable _
              if T.graph.Adj u v' ∧ (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v'
              then (du : WithTop W) + T.travelTime u v' (a + du)
              else st.cost v'
            parent := fun v' =>
              let _ : Decidable (T.graph.Adj u v' ∧
                (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') :=
                Classical.propDecidable _
              if T.graph.Adj u v' ∧ (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v'
              then some u
              else st.parent v'
            done := false
            steps := st.steps + 1 }

/-- Once `st.done = true`, `alg1PrimeStep` is a fixed point. -/
theorem alg1PrimeStep_of_done (T : TimeDependentNetwork V W) (s : V) (a : W)
    {st : DijkstraState V W} (h : st.done = true) :
    alg1PrimeStep T s a st = st := by
  cases T
  unfold alg1PrimeStep
  simp [h]

/-- **Algorithm 1'** (Definition 2, `main.tex:238-240`): run `alg1PrimeStep` until termination
(guaranteed within `Fintype.card V + 1` iterations). -/
noncomputable def alg1Prime (T : TimeDependentNetwork V W) (t s : V) (a : W) :
    DijkstraState V W :=
  (alg1PrimeStep T s a)^[Fintype.card V + 1] (initDijkstraState t)

/-- Single iteration of **Algorithm 1** (`alg:dijkstra_alg`, `main.tex:168-189`) on transpose
digraph `G'` with finite fee map `f'` and balance map `b'`, relaxing an arc `(u, v')` iff
`c_{v'} < c(v') ∧ a + c(u) ≤ b'(u, v')` (using `c_{v'} = c(u) + f'((u, v'), a + c(u))`; see
`alg1_literal_line9_counterexample` for the line-182 pseudocode note). -/
noncomputable def alg1Step (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    (st : DijkstraState V W) : DijkstraState V W :=
  if st.done then st
  else
    match extractMinVertex st with
    | none => { st with done := true }
    | some u =>
      if u = s then
        { st with settled := insert u st.settled, done := true, steps := st.steps + 1 }
      else
        match st.cost u with
        | ⊤ => { st with done := true }
        | (du : W) =>
          { settled := insert u st.settled
            cost := fun v' =>
              let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') :=
                Classical.propDecidable _
              if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
              then ((du + f' u v' (a + du) : W) : WithTop W)
              else st.cost v'
            parent := fun v' =>
              let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') :=
                Classical.propDecidable _
              if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                  ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
              then some u
              else st.parent v'
            done := false
            steps := st.steps + 1 }

/-- Once `st.done = true`, `alg1Step` is a fixed point. -/
theorem alg1Step_of_done (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    {st : DijkstraState V W} (h : st.done = true) :
    alg1Step G' f' b' s a st = st := by
  unfold alg1Step
  simp [h]

/-- Step equation for `alg1Step` when no unsettled vertex has finite cost. -/
theorem alg1Step_of_none (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    {st : DijkstraState V W} (hd : st.done = false) (hmin : extractMinVertex st = none) :
    alg1Step G' f' b' s a st = { st with done := true } := by
  unfold alg1Step
  simp [hd, hmin]

/-- Step equation for `alg1Step` when `u = s` is extracted. -/
theorem alg1Step_of_some_eq (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    {st : DijkstraState V W} (hd : st.done = false) (hmin : extractMinVertex st = some s) :
    alg1Step G' f' b' s a st =
      { st with settled := insert s st.settled, done := true, steps := st.steps + 1 } := by
  unfold alg1Step
  simp [hd, hmin]

/-- Step equation for `alg1Step` when an extracted vertex `u ≠ s` has cost `⊤`. -/
theorem alg1Step_of_some_top (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    {st : DijkstraState V W} {u : V} (hd : st.done = false)
    (hmin : extractMinVertex st = some u) (hus : u ≠ s) (hcu : st.cost u = ⊤) :
    alg1Step G' f' b' s a st = { st with done := true } := by
  unfold alg1Step
  simp [hd, hmin, hus, hcu]

/-- Step equation for `alg1Step` when an unsettled vertex `u ≠ s` with finite cost `du` is
extracted. -/
theorem alg1Step_of_some_ne (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (s : V) (a : W)
    {st : DijkstraState V W} {u : V} {du : W} (hd : st.done = false)
    (hmin : extractMinVertex st = some u) (hus : u ≠ s) (hcu : st.cost u = (du : WithTop W)) :
    alg1Step G' f' b' s a st =
      { settled := insert u st.settled
        cost := fun v' =>
          let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
            ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') := Classical.propDecidable _
          if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
              ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
          then ((du + f' u v' (a + du) : W) : WithTop W)
          else st.cost v'
        parent := fun v' =>
          let _ : Decidable (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
            ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') := Classical.propDecidable _
          if G'.Adj u v' ∧ a + du ≤ b' u v' ∧
              ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
          then some u
          else st.parent v'
        done := false
        steps := st.steps + 1 } := by
  unfold alg1Step
  simp [hd, hmin, hus, hcu]

/-- Each iteration of `alg1Step` never decreases the step counter. -/
theorem alg1Step_steps_mono (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    (s : V) (a : W) (st : DijkstraState V W) :
    st.steps ≤ (alg1Step G' f' b' s a st).steps := by
  unfold alg1Step
  by_cases hd : st.done = true
  · simp [hd]
  · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]
    cases extractMinVertex st with
    | none => exact le_rfl
    | some u =>
      by_cases hus : u = s
      · simp [hus]
      · simp only [hus, ↓reduceIte]
        cases st.cost u <;> simp

/-- **Algorithm 1** (`alg:dijkstra_alg`, `main.tex:168-189`): unidirectional Dijkstra variant for
LN path planning on `G^T`. -/
noncomputable def alg1 (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (t s : V) (a : W) :
    DijkstraState V W :=
  (alg1Step G' f' b' s a)^[Fintype.card V + 1] (initDijkstraState t)

/-- Unfolding equation for `alg1` as iterated `alg1Step`. -/
theorem alg1_eq_iterate (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W) (t s : V) (a : W) :
    alg1 G' f' b' t s a = (alg1Step G' f' b' s a)^[Fintype.card V + 1] (initDijkstraState t) := by
  rfl

/-- Exact step-by-step equivalence between Algorithm 1 (`alg1Step`) with `(f', b')` and
Algorithm 1' (`alg1PrimeStep`) with barrier fee map `withBarrier b' f'`. -/
theorem alg1Step_eq_alg1PrimeStep (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    [∀ u v x, Decidable (x ≤ b' u v)] (s : V) (a : W) (st : DijkstraState V W) :
    alg1Step G' f' b' s a st = alg1PrimeStep ⟨G', withBarrier b' f'⟩ s a st := by
  unfold alg1Step alg1PrimeStep
  by_cases hdone : st.done = true
  · simp [hdone]
  · have hdone_f : st.done = false := Bool.eq_false_iff.mpr hdone
    simp only [hdone_f, Bool.false_eq_true, ↓reduceIte]
    cases hmin : extractMinVertex st with
    | none => rfl
    | some u =>
      by_cases hus : u = s
      · simp [hus]
      · simp only [hus, ↓reduceIte]
        cases hcu : st.cost u with
        | top => rfl
        | coe du =>
          dsimp only
          have hcond : ∀ v',
              (G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v') ↔
              (G'.Adj u v' ∧
                (du : WithTop W) + withBarrier b' f' u v' (a + du) < st.cost v') := by
            intro v'
            by_cases hb : a + du ≤ b' u v'
            · simp [hb, WithTop.coe_add]
            · simp [hb]
          congr 1
          · funext v'
            by_cases hc : G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
            · have hc' := (hcond v').mp hc
              rw [ite_eq_left hc, ite_eq_left hc', withBarrier_of_le hc.2.1, WithTop.coe_add]
            · have hc' : ¬ (G'.Adj u v' ∧
                  (du : WithTop W) + withBarrier b' f' u v' (a + du) < st.cost v') :=
                fun h => hc ((hcond v').mpr h)
              rw [ite_eq_right hc, ite_eq_right hc']
          · funext v'
            by_cases hc : G'.Adj u v' ∧ a + du ≤ b' u v' ∧
                ((du + f' u v' (a + du) : W) : WithTop W) < st.cost v'
            · have hc' := (hcond v').mp hc
              rw [ite_eq_left hc, ite_eq_left hc']
            · have hc' : ¬ (G'.Adj u v' ∧
                  (du : WithTop W) + withBarrier b' f' u v' (a + du) < st.cost v') :=
                fun h => hc ((hcond v').mpr h)
              rw [ite_eq_right hc, ite_eq_right hc']

/-- Full output equivalence between Algorithm 1 (`alg1`) and Algorithm 1' (`alg1Prime`) with
barrier fee map `withBarrier b' f'` (`main.tex:258-263`). -/
theorem alg1_eq_alg1Prime (G' : Digraph V) (f' : V → V → W → W) (b' : V → V → W)
    [∀ u v x, Decidable (x ≤ b' u v)] (t s : V) (a : W) :
    alg1 G' f' b' t s a = alg1Prime ⟨G', withBarrier b' f'⟩ t s a := by
  unfold alg1 alg1Prime
  have hfun : alg1Step G' f' b' s a = alg1PrimeStep ⟨G', withBarrier b' f'⟩ s a :=
    funext (alg1Step_eq_alg1PrimeStep G' f' b' s a)
  rw [hfun]

end Algorithms

/-! ## `WithTop` order-arithmetic helpers -/

section WithTopHelpers

/-- Left-addition preserves and reflects `≤` in `WithTop W` for any finite `a : W`. -/
theorem withTop_add_le_add_iff_left {W : Type*} [LinearOrder W] [AddCommMonoid W]
    [IsOrderedCancelAddMonoid W] (a : W) (x y : WithTop W) :
    (a : WithTop W) + x ≤ (a : WithTop W) + y ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe b => simp
  | coe b =>
    cases y with
    | top => simp
    | coe c =>
      change ((a + b : W) : WithTop W) ≤ ((a + c : W) : WithTop W) ↔
        (b : WithTop W) ≤ (c : WithTop W)
      simp only [WithTop.coe_le_coe, add_le_add_iff_left]

/-- Adding a finite `a : W` on the left commutes with `extArcStep` of a fee evaluation. -/
theorem withTop_add_arcStep {V W : Type*} [AddCommMonoid W]
    (f : V → V → W → WithTop W) (u v : V) (a du : W) :
    (a : WithTop W) + ((du : WithTop W) + f u v (a + du)) =
      extArcStep f u v ((a + du : W) : WithTop W) := by
  rw [extArcStep_coe, ← add_assoc, WithTop.coe_add]

/-- Adding any `x : WithTop W` on the right to a finite `du : W` never decreases `du`. -/
theorem withTop_coe_le_add {W : Type*} [LinearOrder W] [AddCommMonoid W]
    [CanonicallyOrderedAdd W] (du : W) (x : WithTop W) :
    (du : WithTop W) ≤ (du : WithTop W) + x := by
  cases x with
  | top => rw [WithTop.add_top]; exact le_top
  | coe d => exact WithTop.coe_le_coe.mpr (le_self_add (a := du))

end WithTopHelpers

/-! ## Invariant, path reconstruction, and Kaufman–Smith correctness proof -/

section InvariantCore

variable {V W : Type*}
variable [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W] [CanonicallyOrderedAdd W]

/-- Core running Dijkstra invariant on a time-dependent network `T` with nonnegative consistent
travel-time map, departure vertex `t`, and departure time `a`. Holds for every state with
`done = false`. -/
structure TDNInv (T : TimeDependentNetwork V W) (t : V) (a : W)
    (st : DijkstraState V W) : Prop where
  /-- Departure vertex `t` has cost `0`. -/
  source_cost : st.cost t = 0
  /-- Departure vertex `t` has no predecessor. -/
  source_parent : st.parent t = none
  /-- Every settled vertex has cost at most every unsettled vertex. -/
  settled_le_unsettled : ∀ u ∈ st.settled, ∀ v ∉ st.settled, st.cost u ≤ st.cost v
  /-- Every settled vertex has finite cost. -/
  settled_finite : ∀ u ∈ st.settled, st.cost u ≠ ⊤
  /-- Every settled vertex achieves the global minimum arrival time from `t`. -/
  lower_bound : ∀ v (q : ArrowWalk T.graph.AdjHom t v),
    v ∈ st.settled → (a : WithTop W) + st.cost v ≤ tdnArrivalTime T q (a : WithTop W)
  /-- Every outgoing arc from a settled vertex has been relaxed. -/
  relaxed : ∀ u ∈ st.settled, ∀ du : W, st.cost u = (du : WithTop W) →
    ∀ v', T.graph.Adj u v' →
      st.cost v' ≤ (du : WithTop W) + T.travelTime u v' (a + du)
  /-- Acyclic predecessor tree ranked by settlement order, witnessing every finite non-`t` cost. -/
  parent_spec : ∃ rank : V → ℕ,
    (∀ w ∈ st.settled, rank w < st.settled.card) ∧
    (∀ v, v ≠ t → st.cost v ≠ ⊤ →
      ∃ (u : V) (du : W), st.parent v = some u ∧ u ∈ st.settled ∧ T.graph.Adj u v ∧
        st.cost u = (du : WithTop W) ∧
        st.cost v = (du : WithTop W) + T.travelTime u v (a + du) ∧
        (v ∈ st.settled → rank u < rank v))

/-- Cut lemma for consistent TDNs: along any walk `q` from `t` to an unsettled vertex `v`, there
is an unsettled vertex `x` whose tentative arrival time `a + st.cost x` is at most the arrival
time of `q`. -/
theorem TDNInv.cut {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) {t : V} {a : W}
    {st : DijkstraState V W} (h : TDNInv T t a st)
    {v : V} (q : ArrowWalk T.graph.AdjHom t v) (hv : v ∉ st.settled) :
    ∃ x, x ∉ st.settled ∧ (a : WithTop W) + st.cost x ≤ tdnArrivalTime T q (a : WithTop W) := by
  induction q with
  | nil =>
    refine ⟨t, hv, ?_⟩
    change (a : WithTop W) + st.cost t ≤ tdnArrivalTime T (ArrowWalk.nil t) (a : WithTop W)
    rw [h.source_cost, tdnArrivalTime_nil, add_zero]
  | @cons u w q e ih =>
    change ∃ x, x ∉ st.settled ∧
      (a : WithTop W) + st.cost x ≤ tdnArrivalTime T (ArrowWalk.cons q e) (a : WithTop W)
    rw [tdnArrivalTime_cons]
    by_cases hu : u ∈ st.settled
    · obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp (h.settled_finite u hu)
      have hdu' : st.cost u = (du : WithTop W) := hdu.symm
      have hrel := h.relaxed u hu du hdu' w e.down
      have hlb := h.lower_bound u q hu
      rw [hdu'] at hlb
      have hstep : extArcStep T.travelTime u w ((a + du : W) : WithTop W) ≤
          extArcStep T.travelTime u w (tdnArrivalTime T q (a : WithTop W)) :=
        (isConsistentExtFee_iff_monotone.mp hcons e.down) hlb
      refine ⟨w, hv, ?_⟩
      calc
        (a : WithTop W) + st.cost w
          ≤ (a : WithTop W) + ((du : WithTop W) + T.travelTime u w (a + du)) :=
            (withTop_add_le_add_iff_left a _ _).mpr hrel
        _ = extArcStep T.travelTime u w ((a + du : W) : WithTop W) :=
            withTop_add_arcStep T.travelTime u w a du
        _ ≤ extArcStep T.travelTime u w (tdnArrivalTime T q (a : WithTop W)) := hstep
    · obtain ⟨x, hx, hxq⟩ := ih hu
      refine ⟨x, hx, hxq.trans ?_⟩
      have hmono := le_tdnArrivalTime T ((ArrowWalk.nil u).cons e)
        (tdnArrivalTime T q (a : WithTop W))
      simpa only [tdnArrivalTime_cons, tdnArrivalTime_nil] using hmono

/-- A minimum-cost unsettled vertex achieves the global minimum arrival time over all walks from
`t`. -/
theorem TDNInv.min_unsettled_optimal {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) {t : V} {a : W}
    {st : DijkstraState V W} (h : TDNInv T t a st)
    {u : V} (hu : u ∉ st.settled) (hmin : ∀ v, v ∉ st.settled → st.cost u ≤ st.cost v)
    (q : ArrowWalk T.graph.AdjHom t u) :
    (a : WithTop W) + st.cost u ≤ tdnArrivalTime T q (a : WithTop W) := by
  obtain ⟨x, hx, hxq⟩ := h.cut hcons q hu
  exact ((withTop_add_le_add_iff_left a _ _).mpr (hmin x hx)).trans hxq

/-- If every unsettled vertex has infinite cost, then no walk from `t` to any unsettled vertex
has finite arrival time. -/
theorem TDNInv.unreachable_of_all_top {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) {t : V} {a : W}
    {st : DijkstraState V W} (h : TDNInv T t a st)
    (hnone : ∀ v, v ∉ st.settled → st.cost v = ⊤)
    {v : V} (hv : v ∉ st.settled) (q : ArrowWalk T.graph.AdjHom t v) :
    tdnArrivalTime T q (a : WithTop W) = ⊤ := by
  obtain ⟨x, hx, hxq⟩ := h.cut hcons q hv
  rw [hnone x hx, WithTop.add_top] at hxq
  exact WithTop.top_le_iff.mp hxq

omit [IsOrderedCancelAddMonoid W] [CanonicallyOrderedAdd W] in
/-- Path reconstruction inside `st.settled`: yields a simple path whose vertices all lie in
`st.settled` with `rank ≤ rank v` and whose arrival time equals `a + st.cost v`. -/
theorem reconstructWalk_of_settled [DecidableEq V] {T : TimeDependentNetwork V W}
    {t : V} {a : W} {st : DijkstraState V W} (h : TDNInv T t a st)
    {rank : V → ℕ}
    (hrank : ∀ v, v ≠ t → st.cost v ≠ ⊤ →
      ∃ (u : V) (du : W), st.parent v = some u ∧ u ∈ st.settled ∧ T.graph.Adj u v ∧
        st.cost u = (du : WithTop W) ∧
        st.cost v = (du : WithTop W) + T.travelTime u v (a + du) ∧
        (v ∈ st.settled → rank u < rank v))
    (fuel : ℕ) :
    ∀ v, v ∈ st.settled → rank v < fuel →
      ∃ q : ArrowWalk T.graph.AdjHom t v,
        reconstructWalk T.graph st.parent t fuel v = some q ∧
        q.IsPath ∧
        (∀ w ∈ q.vertices, w ∈ st.settled ∧ rank w ≤ rank v) ∧
        tdnArrivalTime T q (a : WithTop W) = (a : WithTop W) + st.cost v := by
  induction fuel with
  | zero => intro v _ hlt; omega
  | succ fuel ih =>
    intro v hv hlt
    by_cases hvt : v = t
    · subst hvt
      refine ⟨ArrowWalk.nil v, reconstructWalk_self T.graph st.parent v (fuel + 1),
        ArrowWalk.isPath_nil v, ?_, ?_⟩
      · intro w hw
        rw [ArrowWalk.vertices_nil, List.mem_singleton] at hw
        subst hw
        exact ⟨hv, le_rfl⟩
      · rw [tdnArrivalTime_nil, h.source_cost, add_zero]
    · obtain ⟨u, du, hpu, hu_s, hadj, hcu, hcv, hru⟩ := hrank v hvt (h.settled_finite v hv)
      have hru_lt : rank u < rank v := hru hv
      obtain ⟨q₀, hrec₀, hpath₀, hverts₀, harr₀⟩ := ih u hu_s (by omega)
      refine ⟨q₀.cons ⟨hadj⟩, ?_, ?_, ?_, ?_⟩
      · rw [reconstructWalk_succ_of_ne T.graph st.parent t fuel hvt hpu hadj, hrec₀]
        rfl
      · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.nodup_append]
        refine ⟨(ArrowWalk.isPath_def _).mp hpath₀, List.nodup_singleton v, ?_⟩
        intro w hw v' hv' heq
        rw [List.mem_singleton] at hv'
        subst hv'; subst heq
        have hwle := (hverts₀ w hw).2
        omega
      · intro w hw
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact ⟨(hverts₀ w hw).1, (hverts₀ w hw).2.trans (Nat.le_of_lt hru_lt)⟩
        · exact ⟨hv, le_rfl⟩
      · rw [tdnArrivalTime_cons, harr₀, hcu, hcv, ← WithTop.coe_add]
        exact (withTop_add_arcStep T.travelTime u v a du).symm

omit [IsOrderedCancelAddMonoid W] [CanonicallyOrderedAdd W] in
/-- Full path reconstruction from any vertex `v` with finite `st.cost v` using fuel
`Fintype.card V`: yields a simple path `q` from `t` to `v` with all vertices in
`insert v st.settled` and exact arrival time `(a : WithTop W) + st.cost v`. -/
theorem TDNInv.reconstruct_finite [Fintype V] [DecidableEq V]
    {T : TimeDependentNetwork V W} {t : V} {a : W}
    {st : DijkstraState V W} (h : TDNInv T t a st) {v : V} (hfin : st.cost v ≠ ⊤) :
    ∃ q : ArrowWalk T.graph.AdjHom t v,
      reconstructWalk T.graph st.parent t (Fintype.card V) v = some q ∧
      q.IsPath ∧
      (∀ w ∈ q.vertices, w = v ∨ w ∈ st.settled) ∧
      tdnArrivalTime T q (a : WithTop W) = (a : WithTop W) + st.cost v := by
  obtain ⟨rank, hrb, hps⟩ := h.parent_spec
  have hcard_le : st.settled.card ≤ Fintype.card V := Finset.card_le_univ _
  by_cases hvt : v = t
  · subst hvt
    refine ⟨ArrowWalk.nil v, reconstructWalk_self T.graph st.parent v (Fintype.card V),
      ArrowWalk.isPath_nil v, ?_, ?_⟩
    · intro w hw
      rw [ArrowWalk.vertices_nil, List.mem_singleton] at hw
      exact Or.inl hw
    · rw [tdnArrivalTime_nil, h.source_cost, add_zero]
  · by_cases hvs : v ∈ st.settled
    · obtain ⟨q, hrec, hpath, hverts, harr⟩ :=
        reconstructWalk_of_settled h hps (Fintype.card V) v hvs ((hrb v hvs).trans_le hcard_le)
      exact ⟨q, hrec, hpath, fun w hw => Or.inr (hverts w hw).1, harr⟩
    · obtain ⟨u, du, hpu, hu_s, hadj, hcu, hcv, _⟩ := hps v hvt hfin
      have hcard_lt : st.settled.card < Fintype.card V := by
        have hss : st.settled ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
            hvs (heq ▸ Finset.mem_univ v)⟩
        exact Finset.card_lt_card hss
      obtain ⟨fuel, hfuel⟩ : ∃ fuel, Fintype.card V = fuel + 1 := ⟨Fintype.card V - 1, by omega⟩
      have hru_lt : rank u < fuel := by
        have := hrb u hu_s
        omega
      obtain ⟨q₀, hrec₀, hpath₀, hverts₀, harr₀⟩ :=
        reconstructWalk_of_settled h hps fuel u hu_s hru_lt
      refine ⟨q₀.cons ⟨hadj⟩, ?_, ?_, ?_, ?_⟩
      · rw [hfuel, reconstructWalk_succ_of_ne T.graph st.parent t fuel hvt hpu hadj, hrec₀]
        rfl
      · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.nodup_append]
        refine ⟨(ArrowWalk.isPath_def _).mp hpath₀, List.nodup_singleton v, ?_⟩
        intro w hw v' hv' heq
        rw [List.mem_singleton] at hv'
        subst hv'; subst heq
        exact hvs (hverts₀ w hw).1
      · intro w hw
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact Or.inr (hverts₀ w hw).1
        · exact Or.inl rfl
      · rw [tdnArrivalTime_cons, harr₀, hcu, hcv, ← WithTop.coe_add]
        exact (withTop_add_arcStep T.travelTime u v a du).symm

omit [IsOrderedCancelAddMonoid W] [CanonicallyOrderedAdd W] in
/-- Initial state satisfies `TDNInv`. -/
theorem TDNInv.init [DecidableEq V] (T : TimeDependentNetwork V W) (t : V) (a : W) :
    TDNInv T t a (initDijkstraState t) where
  source_cost := by simp [initDijkstraState]
  source_parent := rfl
  settled_le_unsettled := fun _ hu => absurd hu (Finset.notMem_empty _)
  settled_finite := fun _ hu => absurd hu (Finset.notMem_empty _)
  lower_bound := fun _ _ hu => absurd hu (Finset.notMem_empty _)
  relaxed := fun _ hu => absurd hu (Finset.notMem_empty _)
  parent_spec := ⟨fun _ => 0, fun _ hw => absurd hw (Finset.notMem_empty _), fun v hvt hfin => by
    simp [initDijkstraState, Function.update_of_ne hvt] at hfin⟩

/-- Core relaxation step preserves `TDNInv` when settling a minimum-cost unsettled vertex `u`
with finite cost `du`. Shared between Algorithm 1' and Algorithm 2. -/
theorem TDNInv.relax_step [DecidableEq V] {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) {t : V} {a : W}
    {st : DijkstraState V W} (h : TDNInv T t a st)
    {u : V} (hu_not : u ∉ st.settled) {du : W} (hcu : st.cost u = (du : WithTop W))
    (hu_min : ∀ v, v ∉ st.settled → st.cost u ≤ st.cost v) :
    let cost' : V → WithTop W := fun v' =>
      let _ : Decidable (T.graph.Adj u v' ∧
        (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') := Classical.propDecidable _
      if T.graph.Adj u v' ∧ (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v'
      then (du : WithTop W) + T.travelTime u v' (a + du)
      else st.cost v'
    let parent' : V → Option V := fun v' =>
      let _ : Decidable (T.graph.Adj u v' ∧
        (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v') := Classical.propDecidable _
      if T.graph.Adj u v' ∧ (du : WithTop W) + T.travelTime u v' (a + du) < st.cost v'
      then some u
      else st.parent v'
    TDNInv T t a ⟨insert u st.settled, cost', parent', false, st.steps + 1⟩ := by
  intro cost' parent'
  have hu_opt : ∀ q : ArrowWalk T.graph.AdjHom t u,
      (a : WithTop W) + st.cost u ≤ tdnArrivalTime T q (a : WithTop W) :=
    h.min_unsettled_optimal hcons hu_not hu_min
  have hcand_ge : ∀ v', st.cost u ≤ (du : WithTop W) + T.travelTime u v' (a + du) := fun v' => by
    rw [hcu]; exact withTop_coe_le_add du _
  have hno_upd_settled : ∀ w ∈ insert u st.settled,
      ¬ (T.graph.Adj u w ∧ (du : WithTop W) + T.travelTime u w (a + du) < st.cost w) := by
    intro w hw hupd
    have hle : st.cost w ≤ st.cost u := by
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact le_rfl
      · exact h.settled_le_unsettled w hws u hu_not
    exact not_lt.mpr (hle.trans (hcand_ge w)) hupd.2
  have hcost_eq_settled : ∀ w ∈ insert u st.settled, cost' w = st.cost w := fun w hw => by
    dsimp only [cost']
    exact ite_eq_right (hno_upd_settled w hw)
  have hcost_le_old : ∀ v', cost' v' ≤ st.cost v' := fun v' => by
    dsimp only [cost']
    split_ifs with hc
    · exact le_of_lt hc.2
    · exact le_rfl
  have hno_upd_t :
      ¬ (T.graph.Adj u t ∧ (du : WithTop W) + T.travelTime u t (a + du) < st.cost t) := by
    intro hupd
    rw [h.source_cost] at hupd
    have h0 : (0 : WithTop W) ≤ (du : WithTop W) + T.travelTime u t (a + du) :=
      (WithTop.coe_le_coe.mpr (zero_le (a := du))).trans (withTop_coe_le_add du _)
    exact not_lt.mpr h0 hupd.2
  obtain ⟨rank, hrb, hps⟩ := h.parent_spec
  refine
    { source_cost := by
        dsimp only [cost']
        rw [ite_eq_right hno_upd_t, h.source_cost]
      source_parent := by
        dsimp only [parent']
        rw [ite_eq_right hno_upd_t, h.source_parent]
      settled_le_unsettled := fun x hx y hy => by
        dsimp only
        rw [hcost_eq_settled x hx]
        have hx_le_u : st.cost x ≤ st.cost u := by
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact le_rfl
          · exact h.settled_le_unsettled x hxs u hu_not
        have hy' : y ∉ st.settled := fun hys => hy (Finset.mem_insert_of_mem hys)
        dsimp only [cost']
        split_ifs with hupd
        · exact hx_le_u.trans (hcand_ge y)
        · exact hx_le_u.trans (hu_min y hy')
      settled_finite := fun x hx => by
        dsimp only
        rw [hcost_eq_settled x hx]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · rw [hcu]; exact WithTop.coe_ne_top
        · exact h.settled_finite x hxs
      lower_bound := fun v q hv => by
        dsimp only
        rw [hcost_eq_settled v hv]
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hu_opt q
        · exact h.lower_bound v q hvs
      relaxed := fun x hx dx hdx v' hadj => by
        dsimp only at hdx ⊢
        rw [hcost_eq_settled x hx] at hdx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · have hdx' : dx = du := WithTop.coe_injective (hdx.symm.trans hcu)
          subst hdx'
          dsimp only [cost']
          split_ifs with hupd
          · exact le_rfl
          · exact le_of_not_gt fun hlt => hupd ⟨hadj, hlt⟩
        · exact (hcost_le_old v').trans (h.relaxed x hxs dx hdx v' hadj)
      parent_spec := by
        refine ⟨Function.update rank u st.settled.card, ?_, ?_⟩
        · intro w hw
          rw [Finset.card_insert_of_notMem hu_not]
          rcases Finset.mem_insert.mp hw with rfl | hws
          · rw [Function.update_self]; omega
          · have hwu : w ≠ u := fun heq => hu_not (heq ▸ hws)
            rw [Function.update_of_ne hwu]
            have := hrb w hws
            omega
        · intro v hvt hfin
          dsimp only at hfin ⊢
          by_cases hupd : T.graph.Adj u v ∧
              (du : WithTop W) + T.travelTime u v (a + du) < st.cost v
          · have hv_not : v ∉ insert u st.settled := fun hvs => hno_upd_settled v hvs hupd
            refine ⟨u, du, ?_, Finset.mem_insert_self u _, hupd.1, ?_, ?_,
              fun hvs => absurd hvs hv_not⟩
            · dsimp only [parent']; rw [ite_eq_left hupd]
            · rw [hcost_eq_settled u (Finset.mem_insert_self u _), hcu]
            · dsimp only [cost']; rw [ite_eq_left hupd]
          · have hcv : cost' v = st.cost v := by dsimp only [cost']; exact ite_eq_right hupd
            have hpv : parent' v = st.parent v := by dsimp only [parent']; exact ite_eq_right hupd
            rw [hcv] at hfin
            obtain ⟨w, dw, hpw, hws, hadj, hcw, hcvw, hrw⟩ := hps v hvt hfin
            have hwu : w ≠ u := fun heq => hu_not (heq ▸ hws)
            refine ⟨w, dw, by rw [hpv, hpw], Finset.mem_insert_of_mem hws, hadj,
              by rw [hcost_eq_settled w (Finset.mem_insert_of_mem hws), hcw],
              by rw [hcv, hcvw], ?_⟩
            intro hv_ins
            rw [Function.update_of_ne hwu]
            rcases Finset.mem_insert.mp hv_ins with rfl | hvs
            · rw [Function.update_self]
              exact hrb w hws
            · have hvu : v ≠ u := fun heq => hu_not (heq ▸ hvs)
              rw [Function.update_of_ne hvu]
              exact hrw hvs }

end InvariantCore

section AlgorithmProofs

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable [LinearOrder W] [AddCommMonoid W] [IsOrderedCancelAddMonoid W] [CanonicallyOrderedAdd W]

/-- Terminal correctness specification for a Dijkstra state on a TDN `T`:
either `s` is unreachable (`cost s = ⊤` and every walk has arrival time `⊤`), or `cost s = d`
and `reconstructWalk` yields a simple minimum-time path from `t` to `s` of arrival time `a + d`. -/
abbrev TDNDoneSpec (T : TimeDependentNetwork V W) (t s : V) (a : W)
    (st : DijkstraState V W) : Prop :=
  (st.cost s = ⊤ ∧
      ∀ q : ArrowWalk T.graph.AdjHom t s, tdnArrivalTime T q (a : WithTop W) = ⊤) ∨
    (∃ d : W, st.cost s = (d : WithTop W) ∧
      ∃ q : ArrowWalk T.graph.AdjHom t s,
        reconstructWalk T.graph st.parent t (Fintype.card V) s = some q ∧
        q.IsPath ∧
        tdnArrivalTime T q (a : WithTop W) = ((a + d : W) : WithTop W) ∧
        IsMinTimeTDNPath T t s a q)

/-- Combined invariant for Algorithm 1': running invariant when `done = false` and terminal
correctness specification `TDNDoneSpec` when `done = true`. -/
private def Alg1PrimeInv (T : TimeDependentNetwork V W) (t s : V) (a : W)
    (st : DijkstraState V W) : Prop :=
  if st.done then TDNDoneSpec T t s a st else TDNInv T t a st ∧ s ∉ st.settled

private theorem alg1PrimeStep_preserves {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) {t s : V} {a : W}
    {st : DijkstraState V W} (h : Alg1PrimeInv T t s a st) :
    Alg1PrimeInv T t s a (alg1PrimeStep T s a st) ∧
      ((alg1PrimeStep T s a st).done = false →
        st.settled.card < (alg1PrimeStep T s a st).settled.card) := by
  unfold Alg1PrimeInv at h ⊢
  unfold alg1PrimeStep
  by_cases hdone : st.done = true
  · simp only [hdone, ↓reduceIte] at h ⊢
    exact ⟨h, fun hf => by simp at hf⟩
  · have hdone_f : st.done = false := Bool.eq_false_iff.mpr hdone
    simp only [hdone_f, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hinv, hs_not⟩ := h
    cases hmin : extractMinVertex st with
    | none =>
      have hnone := (extractMinVertex_eq_none_iff st).mp hmin
      refine ⟨?_, fun hf => by simp at hf⟩
      simp only [↓reduceIte]
      exact Or.inl ⟨hnone s hs_not, fun q => hinv.unreachable_of_all_top hcons hnone hs_not q⟩
    | some u =>
      obtain ⟨hu_not, hu_fin, hu_min⟩ := extractMinVertex_eq_some_spec hmin
      by_cases hus : u = s
      · subst hus
        simp only [↓reduceIte]
        obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_fin
        have hdu' : st.cost u = (du : WithTop W) := hdu.symm
        obtain ⟨q, hrec, hpath, _, harr⟩ := hinv.reconstruct_finite hu_fin
        refine ⟨Or.inr ⟨du, hdu', q, hrec, hpath, ?_, ?_⟩, fun hf => by simp at hf⟩
        · rw [harr, hdu', ← WithTop.coe_add]
        · rw [isMinTimeTDNPath_iff]
          intro q'
          rw [harr]
          exact hinv.min_unsettled_optimal hcons hu_not hu_min q'
      · simp only [ite_eq_right hus]
        obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_fin
        have hdu' : st.cost u = (du : WithTop W) := hdu.symm
        rw [hdu']
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hinv.relax_step hcons hu_not hdu' hu_min, ?_⟩, ?_⟩
        · intro hs_ins
          rcases Finset.mem_insert.mp hs_ins with hsu | hss
          · exact hus hsu.symm
          · exact hs_not hss
        · intro _
          rw [Finset.card_insert_of_notMem hu_not]
          omega

private theorem alg1Prime_iter_inv {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) (t s : V) (a : W) (k : ℕ) :
    let st := (alg1PrimeStep T s a)^[k] (initDijkstraState t)
    Alg1PrimeInv T t s a st ∧ (st.done = false → k ≤ st.settled.card) := by
  induction k with
  | zero =>
    refine ⟨?_, fun _ => Nat.zero_le _⟩
    simp only [Function.iterate_zero, id_eq, Alg1PrimeInv, initDijkstraState, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨TDNInv.init T t a, Finset.notMem_empty s⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hcard⟩ := ih
    obtain ⟨hinv', hinc⟩ := alg1PrimeStep_preserves hcons hinv
    refine ⟨hinv', fun hnf => ?_⟩
    have hprev_nf : ((alg1PrimeStep T s a)^[k] (initDijkstraState t)).done = false := by
      by_contra hpt
      have hpt' : ((alg1PrimeStep T s a)^[k] (initDijkstraState t)).done = true := by
        cases h : ((alg1PrimeStep T s a)^[k] (initDijkstraState t)).done <;> simp_all
      have hfix := alg1PrimeStep_of_done T s a hpt'
      rw [hfix, hpt'] at hnf
      simp at hnf
    have hle := hcard hprev_nf
    have hlt := hinc hnf
    omega

/-- **Kaufman–Smith (1993) Theorem 4** (proved unconditionally under standard Lean axioms):
Algorithm 1' terminates on any finite TDN `T` with a nonnegative consistent travel-time map,
computing the exact minimum arrival time from `t` to `s` and a simple minimum-time path via
`reconstructWalk`. -/
theorem kaufman_smith_tdn_dijkstra_correct {T : TimeDependentNetwork V W}
    (hcons : IsConsistentExtFee T.graph T.travelTime) (t s : V) (a : W) :
    (alg1Prime T t s a).done = true ∧ TDNDoneSpec T t s a (alg1Prime T t s a) := by
  obtain ⟨hinv, hcard⟩ := alg1Prime_iter_inv hcons t s a (Fintype.card V + 1)
  change Alg1PrimeInv T t s a (alg1Prime T t s a) at hinv
  change (alg1Prime T t s a).done = false → Fintype.card V + 1 ≤ (alg1Prime T t s a).settled.card
    at hcard
  have hdone : (alg1Prime T t s a).done = true := by
    by_contra hnt
    have hnf : (alg1Prime T t s a).done = false := by
      cases h : (alg1Prime T t s a).done <;> simp_all
    have hle := hcard hnf
    have hle' : (alg1Prime T t s a).settled.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  refine ⟨hdone, ?_⟩
  unfold Alg1PrimeInv at hinv
  simpa only [hdone, ↓reduceIte] using hinv

end AlgorithmProofs

/-! ## Headline LN Correctness Theorems: Lemma 5 and Theorem 7 -/

section LNCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

omit [LinearOrder V] in
/-- Bridge turning a `TDNDoneSpec` on `N.toTransposeTDN` into the full LN optimality and
reconstructed lowest-fee simple-path guarantee in `N`. -/
theorem ln_correct_of_tdnDoneSpec (N : LNNetwork V) (s t : V) (a : NNReal)
    {st : DijkstraState V NNReal} (hspec : TDNDoneSpec N.toTransposeTDN t s a st) :
    (st.cost s = ⊤ ∧
        ∀ p : ArrowWalk N.graph.AdjHom s t, ¬ lnWalkFeasible N.linearFee N.balance p a) ∨
      (∃ d : NNReal, st.cost s = (d : WithTop NNReal) ∧
        ∃ q : ArrowWalk N.graph.reverse.AdjHom t s,
          reconstructWalk N.graph.reverse st.parent t (Fintype.card V) s = some q ∧
          let p := (walkReverseEquiv N.graph s t).symm q
          p.IsPath ∧
          IsLowestFeeLNPath N.graph N.linearFee N.balance s t a p ∧
          lnWalkFee N.linearFee p a = d) := by
  classical
  have hbar_eq : N.barrierFee = withBarrier N.balance N.linearFee := by
    funext u v x
    exact N.barrierFee_eq_withBarrier u v x
  rcases hspec with ⟨htop, hall⟩ | ⟨d, hcs, q, hrec, hpath, harr, hmin⟩
  · refine Or.inl ⟨htop, fun p hp => ?_⟩
    have hbar := (lnExtAmount_withBarrier N.balance N.linearFee p a).1 hp
    have htdn := tdnArrivalTime_transposeTDN_walkReverse N.graph N.barrierFee p (a : WithTop NNReal)
    have hinf := hall (walkReverse p)
    rw [htdn, hbar_eq, hbar] at hinf
    exact WithTop.coe_ne_top hinf
  · have hrev : walkReverse ((walkReverseEquiv N.graph s t).symm q) = q := by
      have h := (walkReverseEquiv N.graph s t).apply_symm_apply q
      rwa [walkReverseEquiv_apply] at h
    have hlow : IsLowestFeeLNPath N.graph N.linearFee N.balance s t a
        ((walkReverseEquiv N.graph s t).symm q) := by
      refine (N.tdn_ln_equivalence s t a _).mpr ?_
      rw [hrev]
      exact ⟨by rw [harr]; exact WithTop.coe_ne_top, hmin⟩
    refine Or.inr ⟨d, hcs, q, hrec, ?_, hlow, ?_⟩
    · rw [← isPath_walkReverse_iff, hrev]
      exact hpath
    · have hfeas : lnWalkFeasible N.linearFee N.balance
          ((walkReverseEquiv N.graph s t).symm q) a := by
        by_contra hnf
        have htop := (lnExtAmount_withBarrier N.balance N.linearFee
          ((walkReverseEquiv N.graph s t).symm q) a).2 hnf
        have htdn := tdnArrivalTime_transposeTDN_walkReverse N.graph N.barrierFee
          ((walkReverseEquiv N.graph s t).symm q) (a : WithTop NNReal)
        rw [hrev, harr, hbar_eq, htop] at htdn
        exact WithTop.coe_ne_top htdn
      have hbar := (lnExtAmount_withBarrier N.balance N.linearFee
        ((walkReverseEquiv N.graph s t).symm q) a).1 hfeas
      have htdn := tdnArrivalTime_transposeTDN_walkReverse N.graph N.barrierFee
        ((walkReverseEquiv N.graph s t).symm q) (a : WithTop NNReal)
      rw [hrev, harr, hbar_eq, hbar] at htdn
      have heq : lnRequiredAmount N.linearFee ((walkReverseEquiv N.graph s t).symm q) a = a + d :=
        (WithTop.coe_injective htdn).symm
      rw [lnWalkFee_eq_sub, heq]
      exact add_tsub_cancel_left a d

/-- **Lemma 5** (`thm:uni_correctness`, `main.tex:242-247`): Algorithm 1' for computing a
lowest-fee path in the LN graph `N` with barrier fee map `f_{br}^∞` is correct. It terminates,
reports `⊤` iff no feasible payment path exists, and otherwise returns the exact minimum fee and
reconstructs a simple lowest-fee feasible path in `N`. -/
theorem alg1Prime_ln_correct (N : LNNetwork V) (s t : V) (a : NNReal) :
    let st := alg1Prime N.toTransposeTDN t s a
    st.done = true ∧
      ((st.cost s = ⊤ ∧
          ∀ p : ArrowWalk N.graph.AdjHom s t, ¬ lnWalkFeasible N.linearFee N.balance p a) ∨
        (∃ d : NNReal, st.cost s = (d : WithTop NNReal) ∧
          ∃ q : ArrowWalk N.graph.reverse.AdjHom t s,
            reconstructWalk N.graph.reverse st.parent t (Fintype.card V) s = some q ∧
            let p := (walkReverseEquiv N.graph s t).symm q
            p.IsPath ∧
            IsLowestFeeLNPath N.graph N.linearFee N.balance s t a p ∧
            lnWalkFee N.linearFee p a = d)) := by
  have hcons : IsConsistentExtFee N.toTransposeTDN.graph N.toTransposeTDN.travelTime :=
    isConsistentExtFee_transpose N.barrierFee_isConsistent
  obtain ⟨hdone, hspec⟩ := kaufman_smith_tdn_dijkstra_correct hcons t s a
  exact ⟨hdone, ln_correct_of_tdnDoneSpec N s t a hspec⟩

/-- **Theorem 7** (`main.tex:258-263`): Algorithm 1 (`alg:dijkstra_alg`) for computing a
lowest-fee path in the LN graph `N` with fee map `f_{br}` and balance constraints `b` is
correct. -/
theorem alg1_ln_correct (N : LNNetwork V) (s t : V) (a : NNReal) :
    let st := alg1 N.graph.reverse (transposeFee N.linearFee) (transposeBalance N.balance) t s a
    st.done = true ∧
      ((st.cost s = ⊤ ∧
          ∀ p : ArrowWalk N.graph.AdjHom s t, ¬ lnWalkFeasible N.linearFee N.balance p a) ∨
        (∃ d : NNReal, st.cost s = (d : WithTop NNReal) ∧
          ∃ q : ArrowWalk N.graph.reverse.AdjHom t s,
            reconstructWalk N.graph.reverse st.parent t (Fintype.card V) s = some q ∧
            let p := (walkReverseEquiv N.graph s t).symm q
            p.IsPath ∧
            IsLowestFeeLNPath N.graph N.linearFee N.balance s t a p ∧
            lnWalkFee N.linearFee p a = d)) := by
  classical
  have htrav : withBarrier (transposeBalance N.balance) (transposeFee N.linearFee) =
      transposeFee N.barrierFee := by
    funext u v x
    rw [transposeFee_apply, N.barrierFee_eq_withBarrier]
    by_cases h : x ≤ N.balance v u
    · have h' : x ≤ transposeBalance N.balance u v := by simpa using h
      rw [withBarrier_of_le h', withBarrier_of_le h, transposeFee_apply]
    · have h' : ¬ x ≤ transposeBalance N.balance u v := by simpa using h
      rw [withBarrier_of_not_le h', withBarrier_of_not_le h]
  have heq : alg1 N.graph.reverse (transposeFee N.linearFee) (transposeBalance N.balance) t s a =
      alg1Prime N.toTransposeTDN t s a := by
    rw [alg1_eq_alg1Prime]
    change alg1Prime ⟨N.graph.reverse, withBarrier (transposeBalance N.balance)
        (transposeFee N.linearFee)⟩ t s a = _
    rw [htrav]
  simpa only [heq] using alg1Prime_ln_correct N s t a

end LNCorrectness

attribute [nolint defsWithUnderscore] DijkstraState.settled DijkstraState.cost
  DijkstraState.parent DijkstraState.done DijkstraState.steps initDijkstraState extractMinVertex
  reconstructWalk alg1PrimeStep alg1Prime alg1Step alg1 TDNDoneSpec

end Papers.arxiv_2501_11419
