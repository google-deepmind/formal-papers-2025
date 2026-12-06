module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.DropRight
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# The game of Snake on a graph (Section 2)

This module formalizes Section 2 (and Appendix A) of Graafsma, Manthey, and Skopalik,
*Playing Snake on a Graph* (`arXiv:2506.21281`), defining snake positions, legal moves,
eating apples, valid time-indexed plays, the no-repetition winning condition, the
history-free equivalence theorem, and all five Section 2 observations:

- Observation 2.1 (`obs: apple on snake`): `ValidPlay.apple_notMem_snake`
- Observation 2.2 (`obs: no Ham path`): `not_snakeWinnable_of_no_hamPath`
- Observation 2.3 (`obs: ham-win`): `snakeWinnable_of_isHamiltonian`
- Observation 2.4 (`obs: bipartite ham path`): `not_snakeWinnable_of_bipartite_imbalance`
- Observation 2.5 (`obs: degree_one`): `not_snakeWinnable_of_degree_one`
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph

/-! ### Snake positions -/

/-- A snake position on a simple graph `G`: a nonempty list of distinct vertices forming a
simple path from head (`verts.head`) to tail (`verts.getLast`). -/
@[ext]
structure SnakePos {V : Type*} (G : SimpleGraph V) where
  /-- Ordered vertices of the snake from head `s₁` to tail `s_ℓ`. -/
  verts : List V
  /-- The snake occupies at least one vertex. -/
  nonempty : verts ≠ []
  /-- The snake occupies each vertex at most once. -/
  nodup : verts.Nodup
  /-- Consecutive vertices along the snake are adjacent in `G`. -/
  isChain : verts.IsChain G.Adj

namespace SnakePos

variable {V : Type*} {G : SimpleGraph V}

/-- The head vertex `s₁` of a snake position. -/
@[expose] def head (S : SnakePos G) : V :=
  S.verts.head S.nonempty

/-- The tail vertex `s_ℓ` of a snake position. -/
@[expose] def tail (S : SnakePos G) : V :=
  S.verts.getLast S.nonempty

/-- The length `ℓ` (number of vertices) of a snake position. -/
@[expose] def length (S : SnakePos G) : ℕ :=
  S.verts.length

/-- The set of unoccupied vertices `V \ S`. -/
@[expose] def unoccupied (S : SnakePos G) : Set V :=
  {v | v ∉ S.verts}

/-- A snake position of length `1` occupying a single vertex `v`. -/
@[expose] def singleton (G : SimpleGraph V) (v : V) : SnakePos G where
  verts := [v]
  nonempty := List.cons_ne_nil v []
  nodup := List.nodup_singleton v
  isChain := List.isChain_singleton v

@[simp]
theorem singleton_verts (v : V) : (singleton G v).verts = [v] := rfl

@[simp]
theorem singleton_head (v : V) : (singleton G v).head = v := rfl

@[simp]
theorem singleton_tail (v : V) : (singleton G v).tail = v := rfl

@[simp]
theorem singleton_length (v : V) : (singleton G v).length = 1 := rfl

/-- The length of a snake position equals the length of its vertex list. -/
theorem verts_length (S : SnakePos G) : S.verts.length = S.length := rfl

/-- The head of a snake position is the `0`-th vertex of `S.verts`. -/
theorem head_eq_getElem_zero (S : SnakePos G) :
    S.head = S.verts[0]'(List.length_pos_iff.mpr S.nonempty) :=
  List.head_eq_getElem_zero S.nonempty

/-- When `S.verts = x :: t`, the head of `S` is `x`. -/
theorem head_eq_of_verts_cons {S : SnakePos G} {x : V} {t : List V} (h : S.verts = x :: t) :
    S.head = x := by
  simp [head, h]

/-- The tail of a snake position is the last element of `S.verts`. -/
theorem tail_eq_getLast (S : SnakePos G) : S.tail = S.verts.getLast S.nonempty := rfl

/-- The tail of a snake position is the last indexed vertex `S.verts[S.verts.length - 1]`. -/
theorem tail_eq_getElem (S : SnakePos G) :
    S.tail = S.verts[S.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr S.nonempty)
      Nat.one_pos) :=
  List.getLast_eq_getElem S.nonempty

theorem length_pos (S : SnakePos G) : 0 < S.length :=
  List.length_pos_iff.mpr S.nonempty

theorem one_le_length (S : SnakePos G) : 1 ≤ S.length :=
  S.length_pos

theorem head_mem (S : SnakePos G) : S.head ∈ S.verts :=
  List.head_mem S.nonempty

theorem tail_mem (S : SnakePos G) : S.tail ∈ S.verts :=
  List.getLast_mem S.nonempty

theorem head_eq_tail_iff (S : SnakePos G) : S.head = S.tail ↔ S.length = 1 := by
  rcases h : S.verts with _ | ⟨x, l⟩
  · exact absurd h S.nonempty
  · cases l with
    | nil => simp [head, tail, length, h]
    | cons y t =>
      simp only [head, tail, length, h, List.head_cons, List.getLast_cons (List.cons_ne_nil y t),
        List.length_cons, Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
      have hnd := S.nodup
      rw [h, List.nodup_cons] at hnd
      intro hxy
      exact hnd.1 (hxy ▸ List.getLast_mem (List.cons_ne_nil y t))

theorem length_le_card [Fintype V] (S : SnakePos G) : S.length ≤ Fintype.card V := by
  classical
  have hcard : S.verts.toFinset.card = S.length := List.toFinset_card_of_nodup S.nodup
  rw [← hcard]
  exact Finset.card_le_univ _

theorem mem_verts_of_length_eq_card [Fintype V] (S : SnakePos G)
    (hlen : S.length = Fintype.card V) (v : V) : v ∈ S.verts := by
  classical
  have hcard : S.verts.toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup S.nodup]
    exact hlen
  have huniv : S.verts.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)

theorem exists_notMem_of_length_lt_card [Fintype V] (S : SnakePos G)
    (hlt : S.length < Fintype.card V) : ∃ v : V, v ∉ S.verts := by
  classical
  have hcard : S.verts.toFinset.card < Fintype.card V := by
    rw [List.toFinset_card_of_nodup S.nodup]; exact hlt
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    simpa [Finset.card_univ] using hcard : S.verts.toFinset.card < (Finset.univ : Finset V).card)
  exact ⟨v, fun h ↦ hv (List.mem_toFinset.mpr h)⟩

theorem head_ne_of_notMem (S : SnakePos G) {v : V} (hv : v ∉ S.verts) : S.head ≠ v :=
  fun h ↦ hv (h ▸ S.head_mem)

/-- Legal move predicate for the head of snake `S` moving to vertex `v`: `v` is adjacent to
`S.head`, and either `v` is unoccupied or (`3 ≤ S.length` and `v = S.tail`). -/
@[expose] def LegalMove (S : SnakePos G) (v : V) : Prop :=
  G.Adj S.head v ∧ (v ∉ S.verts ∨ (3 ≤ S.length ∧ v = S.tail))

theorem LegalMove.adj {S : SnakePos G} {v : V} (h : S.LegalMove v) : G.Adj S.head v :=
  h.1

theorem LegalMove.notMem_dropLast {S : SnakePos G} {v : V} (h : S.LegalMove v) :
    v ∉ S.verts.dropLast := by
  rcases h.2 with hnot | ⟨_, rfl⟩
  · exact fun hv ↦ hnot (List.dropLast_sublist S.verts |>.subset hv)
  · have hEq : S.verts.dropLast ++ [S.tail] = S.verts := List.dropLast_append_getLast S.nonempty
    have hnd : (S.verts.dropLast ++ [S.tail]).Nodup := hEq.symm ▸ S.nodup
    rw [List.nodup_append] at hnd
    intro hv
    exact hnd.2.2 S.tail hv S.tail (List.mem_singleton_self _) rfl

/-- The snake position after eating an apple at unoccupied neighbor `v` (a type-`α` move). -/
@[expose] def eatStep (S : SnakePos G) (v : V) (hadj : G.Adj S.head v) (hnot : v ∉ S.verts) :
    SnakePos G where
  verts := v :: S.verts
  nonempty := List.cons_ne_nil v S.verts
  nodup := List.nodup_cons.mpr ⟨hnot, S.nodup⟩
  isChain := by
    rcases h : S.verts with _ | ⟨x, l⟩
    · exact absurd h S.nonempty
    · have hch := S.isChain
      rw [h] at hch
      have hx : S.head = x := by simp [head, h]
      rw [List.isChain_cons_cons]
      exact ⟨hx ▸ hadj.symm, hch⟩

@[simp]
theorem eatStep_verts (S : SnakePos G) (v : V) (hadj : G.Adj S.head v) (hnot : v ∉ S.verts) :
    (S.eatStep v hadj hnot).verts = v :: S.verts := rfl

@[simp]
theorem eatStep_head (S : SnakePos G) (v : V) (hadj : G.Adj S.head v) (hnot : v ∉ S.verts) :
    (S.eatStep v hadj hnot).head = v := rfl

@[simp]
theorem eatStep_tail (S : SnakePos G) (v : V) (hadj : G.Adj S.head v) (hnot : v ∉ S.verts) :
    (S.eatStep v hadj hnot).tail = S.tail := by
  simp [tail, eatStep, List.getLast_cons S.nonempty]

@[simp]
theorem eatStep_length (S : SnakePos G) (v : V) (hadj : G.Adj S.head v) (hnot : v ∉ S.verts) :
    (S.eatStep v hadj hnot).length = S.length + 1 := rfl

/-- The snake position after a non-eating legal move to `v` (type `β` or `γ`). -/
@[expose] def moveStep (S : SnakePos G) (v : V) (hleg : S.LegalMove v) : SnakePos G where
  verts := v :: S.verts.dropLast
  nonempty := List.cons_ne_nil v _
  nodup := List.nodup_cons.mpr ⟨hleg.notMem_dropLast,
    S.nodup.sublist (List.dropLast_sublist S.verts)⟩
  isChain := by
    rcases h : S.verts with _ | ⟨x, l⟩
    · exact absurd h S.nonempty
    · cases l with
      | nil => simp [List.dropLast]
      | cons y t =>
        have hch := S.isChain
        rw [h] at hch
        have hdl : (x :: y :: t).dropLast = x :: (y :: t).dropLast := rfl
        rw [hdl, List.isChain_cons_cons]
        have hx : S.head = x := by simp [head, h]
        refine ⟨hx ▸ hleg.1.symm, ?_⟩
        have hsub : List.IsPrefix ((x :: y :: t).dropLast) (x :: y :: t) :=
          List.dropLast_prefix _
        exact hdl ▸ hch.prefix hsub

@[simp]
theorem moveStep_verts (S : SnakePos G) (v : V) (hleg : S.LegalMove v) :
    (S.moveStep v hleg).verts = v :: S.verts.dropLast := rfl

@[simp]
theorem moveStep_head (S : SnakePos G) (v : V) (hleg : S.LegalMove v) :
    (S.moveStep v hleg).head = v := rfl

@[simp]
theorem moveStep_length (S : SnakePos G) (v : V) (hleg : S.LegalMove v) :
    (S.moveStep v hleg).length = S.length := by
  simp only [length, moveStep, List.length_cons, List.length_dropLast]
  have := S.length_pos
  unfold length at this
  omega

/-- Auxiliary walk builder from a nonempty `IsChain` list. -/
private def buildWalk : (l : List V) → (hne : l ≠ []) → l.IsChain G.Adj →
    G.Walk (l.head hne) (l.getLast hne)
  | [_], _, _ => Walk.nil
  | _ :: y :: t, _, hch =>
    Walk.cons (List.isChain_cons_cons.mp hch).1
      (buildWalk (y :: t) (List.cons_ne_nil y t) (List.isChain_cons_cons.mp hch).2)

private theorem buildWalk_support : ∀ (l : List V) (hne : l ≠ []) (hch : l.IsChain G.Adj),
    (buildWalk l hne hch).support = l
  | [_], _, _ => rfl
  | x :: y :: t, _, hch => by
    change x :: (buildWalk (y :: t) (List.cons_ne_nil y t)
      (List.isChain_cons_cons.mp hch).2).support = x :: y :: t
    rw [buildWalk_support]

/-- Every snake position corresponds to a simple `G.Walk` from its head to its tail. -/
def toWalk (S : SnakePos G) : G.Walk S.head S.tail :=
  buildWalk S.verts S.nonempty S.isChain

theorem toWalk_support (S : SnakePos G) : S.toWalk.support = S.verts :=
  buildWalk_support S.verts S.nonempty S.isChain

theorem toWalk_isPath (S : SnakePos G) : S.toWalk.IsPath :=
  Walk.IsPath.mk' (by rw [S.toWalk_support]; exact S.nodup)

theorem toWalk_length (S : SnakePos G) : S.toWalk.length + 1 = S.length := by
  have h := S.toWalk.length_support
  rw [S.toWalk_support] at h
  exact h.symm

/-- A full-length snake position yields a Hamiltonian walk in `G`. -/
theorem toWalk_isHamiltonian [Fintype V] [DecidableEq V] (S : SnakePos G)
    (hlen : S.length = Fintype.card V) : S.toWalk.IsHamiltonian := by
  intro v
  rw [S.toWalk_support, List.Nodup.count S.nodup,
    ite_eq_left (S.mem_verts_of_length_eq_card hlen v)]

/-- Construct a `SnakePos` from any simple path walk in `G`. -/
@[expose] def ofPath {u v : V} (p : G.Walk u v) (hp : p.IsPath) : SnakePos G where
  verts := p.support
  nonempty := Walk.support_ne_nil p
  nodup := hp.support_nodup
  isChain := p.isChain_adj_support

@[simp]
theorem ofPath_verts {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (ofPath p hp).verts = p.support := rfl

@[simp]
theorem ofPath_head {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (ofPath p hp).head = u := by
  simp [head, ofPath]

@[simp]
theorem ofPath_tail {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (ofPath p hp).tail = v := by
  simp [tail, ofPath]

/-- Any two vertices on a snake position are reachable from each other in `G`. -/
theorem reachable_of_mem {S : SnakePos G} {u v : V} (hu : u ∈ S.verts) (hv : v ∈ S.verts) :
    G.Reachable u v := by
  classical
  rw [← S.toWalk_support] at hu hv
  have hu' : G.Reachable S.head u := (S.toWalk.takeUntil u hu).reachable
  have hv' : G.Reachable S.head v := (S.toWalk.takeUntil v hv).reachable
  exact hu'.symm.trans hv'

/-- Reverse of a snake position (from tail to head). -/
@[expose] def reverse (S : SnakePos G) : SnakePos G where
  verts := S.verts.reverse
  nonempty := List.reverse_ne_nil_iff.mpr S.nonempty
  nodup := List.nodup_reverse.mpr S.nodup
  isChain := by
    rw [List.isChain_reverse]
    exact S.isChain.imp fun _ _ h ↦ h.symm

@[simp]
theorem reverse_verts (S : SnakePos G) : S.reverse.verts = S.verts.reverse := rfl

@[simp]
theorem reverse_length (S : SnakePos G) : S.reverse.length = S.length :=
  List.length_reverse

end SnakePos

/-! ### Valid time-indexed plays and Observation 2.1 (`obs: apple on snake`) -/

/-- One legal game step from `(S, a)` to `(S', a')` when unoccupied vertices remain. -/
def GameStep {V : Type*} (G : SimpleGraph V)
    (S : SnakePos G) (a : V) (S' : SnakePos G) (a' : V) : Prop :=
  (∃ (ha : a ∉ S.verts) (hadj : G.Adj S.head a),
    S' = S.eatStep a hadj ha ∧ a' ∉ S'.verts) ∨
  (∃ v : V, v ≠ a ∧ ∃ hleg : S.LegalMove v,
    S' = S.moveStep v hleg ∧ a' = a)

/-- A valid finite time-indexed play of Snake up to time `T`, starting from `S⁰ = (a₀)` with
initial apple `a¹ ≠ a₀`. -/
structure ValidPlay {V : Type*} (G : SimpleGraph V) (T : ℕ) where
  /-- Snake position `S^t` at time `t ≤ T`. -/
  snake : Fin (T + 1) → SnakePos G
  /-- Apple location `a^t` at time `t ≤ T`. -/
  apple : Fin (T + 1) → V
  /-- Initial vertex `a₀` where the snake starts. -/
  initVert : V
  /-- At time `0`, `S^0 = (a₀)`. -/
  init_snake : snake 0 = SnakePos.singleton G initVert
  /-- The second apple is placed on some vertex `a' ≠ a₀`. -/
  init_apple : apple 0 ≠ initVert
  /-- Every transition from time `t` to `t + 1` is a valid game step. -/
  step : ∀ (t : ℕ) (ht : t < T),
    GameStep G (snake ⟨t, by omega⟩) (apple ⟨t, by omega⟩)
      (snake ⟨t + 1, by omega⟩) (apple ⟨t + 1, by omega⟩)

/-- **Observation 2.1 (`obs: apple on snake`)**: at every time `t` during a valid play of Snake,
the apple location `a` is not occupied by the snake `S^t`. -/
theorem ValidPlay.apple_notMem_snake {V : Type*} {G : SimpleGraph V} {T : ℕ}
    (P : ValidPlay G T) (t : Fin (T + 1)) : P.apple t ∉ (P.snake t).verts := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
    change P.apple 0 ∉ (P.snake 0).verts
    rw [P.init_snake, SnakePos.singleton_verts, List.mem_singleton]
    exact P.init_apple
  | succ k ih =>
    have hk' : k < T := by omega
    have hprev := ih (by omega)
    rcases P.step k hk' with ⟨_, _, _, ha'⟩ | ⟨v, hva, hleg, hS, ha⟩
    · exact ha'
    · rw [hS, ha, SnakePos.moveStep_verts, List.mem_cons, not_or]
      exact ⟨hva.symm, fun hmem ↦ hprev (List.dropLast_sublist _ |>.subset hmem)⟩

/-! ### Winning strategies (exact no-repetition game and history-free equivalence) -/

/-- Exact Snake winning strategy from position `S` and apple `a` with prior position history
`hist`, enforcing the no-repetition losing rule of Section 2.4. Note that when eating `a` brings
the snake to length `|V|`, no unoccupied vertex `a'` exists, so the `eat` premise holds
automatically. -/
inductive SnakeWinsFromNoRepeat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    List (SnakePos G) → SnakePos G → V → Prop where
  | win {hist : List (SnakePos G)} {S : SnakePos G} {a : V}
      (hwin : S.length = Fintype.card V) :
      SnakeWinsFromNoRepeat G hist S a
  | eat {hist : List (SnakePos G)} {S : SnakePos G} {a : V}
      (ha : a ∉ S.verts) (hadj : G.Adj S.head a)
      (hfresh : S.eatStep a hadj ha ∉ S :: hist)
      (hnext : ∀ a' : V, a' ∉ (S.eatStep a hadj ha).verts →
        SnakeWinsFromNoRepeat G (S :: hist) (S.eatStep a hadj ha) a') :
      SnakeWinsFromNoRepeat G hist S a
  | move {hist : List (SnakePos G)} {S : SnakePos G} {a v : V}
      (hva : v ≠ a) (hleg : S.LegalMove v)
      (hfresh : S.moveStep v hleg ∉ S :: hist)
      (hnext : SnakeWinsFromNoRepeat G (S :: hist) (S.moveStep v hleg) a) :
      SnakeWinsFromNoRepeat G hist S a

/-- A finite graph `G` is *snake-winnable* if for every starting apple `a₀` and every second
apple `a₁ ≠ a₀`, the snake has a winning strategy (adhering to the no-repetition rule) from
`S⁰ = (a₀)` and apple `a₁`. -/
def SnakeWinnable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ a₀ a₁ : V, a₁ ≠ a₀ → SnakeWinsFromNoRepeat G [] (SnakePos.singleton G a₀) a₁

/-- History-free winning-strategy predicate for the snake from `(S, a)`. Equivalent to
`SnakeWinsFromNoRepeat G [] S a` by `snakeWinsFromNoRepeat_iff_snakeWinsFrom`. -/
inductive SnakeWinsFrom {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SnakePos G → V → Prop where
  | win {S : SnakePos G} {a : V} (hwin : S.length = Fintype.card V) :
      SnakeWinsFrom G S a
  | eat {S : SnakePos G} {a : V} (ha : a ∉ S.verts) (hadj : G.Adj S.head a)
      (hnext : ∀ a' : V, a' ∉ (S.eatStep a hadj ha).verts →
        SnakeWinsFrom G (S.eatStep a hadj ha) a') :
      SnakeWinsFrom G S a
  | move {S : SnakePos G} {a v : V} (hva : v ≠ a) (hleg : S.LegalMove v)
      (hnext : SnakeWinsFrom G (S.moveStep v hleg) a) :
      SnakeWinsFrom G S a

/-- Depth-bounded version of `SnakeWinsFrom`, used to extract loop-free winning strategies. -/
private inductive SnakeWinsIn {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ℕ → SnakePos G → V → Prop where
  | win {n : ℕ} {S : SnakePos G} {a : V} (hwin : S.length = Fintype.card V) :
      SnakeWinsIn G n S a
  | eat {n : ℕ} {S : SnakePos G} {a : V} (ha : a ∉ S.verts) (hadj : G.Adj S.head a)
      (hnext : ∀ a' : V, a' ∉ (S.eatStep a hadj ha).verts →
        SnakeWinsIn G n (S.eatStep a hadj ha) a') :
      SnakeWinsIn G (n + 1) S a
  | move {n : ℕ} {S : SnakePos G} {a v : V} (hva : v ≠ a) (hleg : S.LegalMove v)
      (hnext : SnakeWinsIn G n (S.moveStep v hleg) a) :
      SnakeWinsIn G (n + 1) S a

private theorem snakeWinsIn_mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m n : ℕ} (hmn : m ≤ n) {S : SnakePos G} {a : V} (h : SnakeWinsIn G m S a) :
    SnakeWinsIn G n S a := by
  induction h generalizing n with
  | win hwin => exact SnakeWinsIn.win hwin
  | eat ha hadj _ ih =>
    cases n with
    | zero => omega
    | succ k => exact SnakeWinsIn.eat ha hadj fun a' ha' ↦ ih a' ha' (by omega)
  | move hva hleg _ ih =>
    cases n with
    | zero => omega
    | succ k => exact SnakeWinsIn.move hva hleg (ih (by omega))

private theorem snakeWinsFrom_iff_exists_snakeWinsIn {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : SnakePos G} {a : V} :
    SnakeWinsFrom G S a ↔ ∃ n : ℕ, SnakeWinsIn G n S a := by
  constructor
  · intro h
    induction h with
    | win hwin => exact ⟨0, SnakeWinsIn.win hwin⟩
    | @eat S a ha hadj _ ih =>
      classical
      choose f hf using fun (a' : {v : V // v ∉ (S.eatStep a hadj ha).verts}) ↦ ih a'.1 a'.2
      let N := Finset.univ.sup (fun (x : {v : V // v ∉ (S.eatStep a hadj ha).verts}) ↦ f x)
      refine ⟨N + 1, SnakeWinsIn.eat ha hadj fun a' ha' ↦ ?_⟩
      exact snakeWinsIn_mono (Finset.le_sup (Finset.mem_univ ⟨a', ha'⟩)) (hf ⟨a', ha'⟩)
    | move hva hleg _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, SnakeWinsIn.move hva hleg hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | win hwin => exact SnakeWinsFrom.win hwin
    | eat ha hadj _ ih => exact SnakeWinsFrom.eat ha hadj ih
    | move hva hleg _ ih => exact SnakeWinsFrom.move hva hleg ih

private theorem snakeWinsFromNoRepeat_of_snakeWinsIn {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    ∀ (n : ℕ) (S : SnakePos G) (a : V) (hist : List (SnakePos G)),
      SnakeWinsIn G n S a →
      (∀ T ∈ hist, T.length < S.length ∨ (T.length = S.length ∧ ¬ SnakeWinsIn G n T a)) →
      SnakeWinsFromNoRepeat G hist S a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S a hist hwin hhist
    classical
    have hex : ∃ k, SnakeWinsIn G k S a := ⟨n, hwin⟩
    have hn₀ : SnakeWinsIn G (Nat.find hex) S a := Nat.find_spec hex
    have hn₀_le : Nat.find hex ≤ n := Nat.find_min' hex hwin
    have hmin : ∀ k < Nat.find hex, ¬ SnakeWinsIn G k S a := fun k hk ↦ Nat.find_min hex hk
    generalize Nat.find hex = n₀ at hn₀ hn₀_le hmin
    cases hn₀ with
    | win hlen => exact SnakeWinsFromNoRepeat.win hlen
    | @eat m S a ha hadj hnext =>
      have hm_lt : m < n := by omega
      have hfresh : S.eatStep a hadj ha ∉ S :: hist := by
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · have hlen := congrArg SnakePos.length heq
          simp only [SnakePos.eatStep_length] at hlen
          omega
        · rcases hhist _ hmem with hlt | ⟨heq, _⟩
          · simp only [SnakePos.eatStep_length] at hlt; omega
          · simp only [SnakePos.eatStep_length] at heq; omega
      refine SnakeWinsFromNoRepeat.eat ha hadj hfresh fun a' ha' ↦
        ih m hm_lt _ a' (S :: hist) (hnext a' ha') ?_
      intro T hT
      simp only [List.mem_cons] at hT
      rcases hT with rfl | hT
      · left; simp
      · left
        rcases hhist T hT with hlt | ⟨heq, _⟩ <;> simp <;> omega
    | @move m S a v hva hleg hnext =>
      have hm_lt : m < n := by omega
      have hm_lt₀ : m < m + 1 := Nat.lt_succ_self m
      have hfresh : S.moveStep v hleg ∉ S :: hist := by
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · exact hmin m hm_lt₀ (heq ▸ hnext)
        · rcases hhist _ hmem with hlt | ⟨_, hnot⟩
          · simp only [SnakePos.moveStep_length] at hlt; omega
          · exact hnot (snakeWinsIn_mono (by omega) hnext)
      refine SnakeWinsFromNoRepeat.move hva hleg hfresh ?_
      refine ih m hm_lt _ a (S :: hist) hnext ?_
      intro T hT
      simp only [List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact Or.inr ⟨by simp, hmin m hm_lt₀⟩
      · rcases hhist T hT with hlt | ⟨heq, hnot⟩
        · exact Or.inl (by simpa using hlt)
        · exact Or.inr ⟨by simpa using heq, fun hm ↦ hnot (snakeWinsIn_mono (by omega) hm)⟩

theorem SnakeWinsFromNoRepeat.toSnakeWinsFrom {V : Type*} [Fintype V] {G : SimpleGraph V}
    {hist : List (SnakePos G)} {S : SnakePos G} {a : V}
    (h : SnakeWinsFromNoRepeat G hist S a) : SnakeWinsFrom G S a := by
  induction h with
  | win hwin => exact SnakeWinsFrom.win hwin
  | eat ha hadj _ _ ih => exact SnakeWinsFrom.eat ha hadj ih
  | move hva hleg _ _ ih => exact SnakeWinsFrom.move hva hleg ih

/-- **Loop-removal equivalence (Section 2.4)**: whenever all positions in `hist` are strictly
shorter than `S` (in particular for `hist = []`), a no-repetition winning strategy exists
if and only if a history-free winning strategy exists. -/
theorem snakeWinsFromNoRepeat_iff_snakeWinsFrom {V : Type*} [Fintype V] {G : SimpleGraph V}
    {hist : List (SnakePos G)} {S : SnakePos G} {a : V}
    (hshort : ∀ T ∈ hist, T.length < S.length) :
    SnakeWinsFromNoRepeat G hist S a ↔ SnakeWinsFrom G S a := by
  refine ⟨SnakeWinsFromNoRepeat.toSnakeWinsFrom, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := snakeWinsFrom_iff_exists_snakeWinsIn.mp h
  exact snakeWinsFromNoRepeat_of_snakeWinsIn n S a hist hn (fun T hT ↦ Or.inl (hshort T hT))

/-- `SnakeWinnable G` holds if and only if for every pair of distinct vertices `a₀ ≠ a₁`,
the snake has a history-free winning strategy from `([a₀], a₁)`. -/
theorem snakeWinnable_iff_snakeWinsFrom {V : Type*} [Fintype V] {G : SimpleGraph V} :
    SnakeWinnable G ↔ ∀ a₀ a₁ : V, a₁ ≠ a₀ → SnakeWinsFrom G (SnakePos.singleton G a₀) a₁ := by
  constructor
  · intro h a₀ a₁ hne
    exact (snakeWinsFromNoRepeat_iff_snakeWinsFrom (by simp)).mp (h a₀ a₁ hne)
  · intro h a₀ a₁ hne
    exact (snakeWinsFromNoRepeat_iff_snakeWinsFrom (by simp)).mpr (h a₀ a₁ hne)

/-- Map a snake position along a graph isomorphism `e : G ≃g H`. -/
@[expose] def SnakePos.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : SnakePos G) : SnakePos H where
  verts := S.verts.map e
  nonempty := by simp [S.nonempty]
  nodup := S.nodup.map e.injective
  isChain := by
    rw [List.isChain_map]
    exact S.isChain.imp fun _ _ hadj ↦ e.map_rel_iff.mpr hadj

/-- Winning strategies are preserved under graph isomorphisms. -/
theorem SnakeWinsFrom.map {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {S : SnakePos G} {a : V}
    (h : SnakeWinsFrom G S a) : SnakeWinsFrom H (S.map e) (e a) := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  induction h with
  | @win S a hlen =>
    exact SnakeWinsFrom.win (by simp [SnakePos.length, SnakePos.map, ← hcard, ← hlen])
  | @eat S a ha hadj _ ih =>
    have ha' : e a ∉ (S.map e).verts := by
      simp [SnakePos.map, e.injective.eq_iff, ha]
    have hadj' : H.Adj (S.map e).head (e a) := by
      simp only [SnakePos.head, SnakePos.map, List.head_map]
      exact e.map_rel_iff.mpr hadj
    refine SnakeWinsFrom.eat ha' hadj' fun b hb ↦ ?_
    have hb' : e.symm b ∉ (S.eatStep a hadj ha).verts := by
      intro hmem
      apply hb
      have h1 : b ∈ (S.eatStep a hadj ha).verts.map e := by
        simpa using List.mem_map_of_mem (f := e) hmem
      simpa [SnakePos.eatStep_verts, SnakePos.map] using h1
    have hEq : (S.map e).eatStep (e a) hadj' ha' = (S.eatStep a hadj ha).map e := by
      apply SnakePos.ext
      simp [SnakePos.eatStep_verts, SnakePos.map]
    rw [hEq]
    simpa using ih (e.symm b) hb'
  | @move S a v hva hleg _ ih =>
    have hva' : e v ≠ e a := e.injective.ne hva
    have hleg' : (S.map e).LegalMove (e v) := by
      refine ⟨?_, ?_⟩
      · simp only [SnakePos.head, SnakePos.map, List.head_map]
        exact e.map_rel_iff.mpr hleg.1
      · rcases hleg.2 with hnot | ⟨h3, htail⟩
        · exact Or.inl (by simp [SnakePos.map, e.injective.eq_iff, hnot])
        · right
          refine ⟨by simpa [SnakePos.length, SnakePos.map] using h3, ?_⟩
          simp only [SnakePos.tail, SnakePos.map, List.getLast_map]
          exact congrArg e htail
    refine SnakeWinsFrom.move hva' hleg' ?_
    have hEq : (S.map e).moveStep (e v) hleg' = (S.moveStep v hleg).map e := by
      apply SnakePos.ext
      simp [SnakePos.moveStep_verts, SnakePos.map, List.map_dropLast]
    rw [hEq]
    exact ih

/-- Snake-winnability is invariant under graph isomorphisms. -/
theorem Iso.snakeWinnable_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : SnakeWinnable G ↔ SnakeWinnable H := by
  simp only [snakeWinnable_iff_snakeWinsFrom]
  constructor
  · intro h b₀ b₁ hne
    have hwin := (h (e.symm b₀) (e.symm b₁) (e.symm.injective.ne hne)).map e
    have hEq : (SnakePos.singleton G (e.symm b₀)).map e = SnakePos.singleton H b₀ := by
      apply SnakePos.ext; simp [SnakePos.map, SnakePos.singleton]
    simpa [hEq] using hwin
  · intro h a₀ a₁ hne
    have hwin := (h (e a₀) (e a₁) (e.injective.ne hne)).map e.symm
    have hEq : (SnakePos.singleton H (e a₀)).map e.symm = SnakePos.singleton G a₀ := by
      apply SnakePos.ext; simp [SnakePos.map, SnakePos.singleton]
    simpa [hEq] using hwin

/-! ### Reusable apple-placer barrier and winning-strategy tools -/

/-- **Apple-placer length-barrier lemma**: if `L < |V|` and for every snake position `S` of
length `L` there exists an unoccupied vertex `a` from which the snake loses, then the snake
loses from every state `(S, a)` of length strictly less than `L`. -/
theorem not_snakeWinsFrom_of_barrier {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L : ℕ} (hLcard : L < Fintype.card V)
    (hbarrier : ∀ S : SnakePos G, S.length = L → ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a)
    {S : SnakePos G} {a : V} (hS : S.length < L) : ¬ SnakeWinsFrom G S a := by
  intro hwin
  induction hwin with
  | @win S' _ hlen => omega
  | @eat S' a' ha' hadj hnext ih =>
    have hlen_le : (S'.eatStep a' hadj ha').length ≤ L := by simp; omega
    by_cases heq : (S'.eatStep a' hadj ha').length = L
    · obtain ⟨b, hb, hnot⟩ := hbarrier _ heq
      exact hnot (hnext b hb)
    · have hlt : (S'.eatStep a' hadj ha').length < L := lt_of_le_of_ne hlen_le heq
      obtain ⟨b, hb⟩ := (S'.eatStep a' hadj ha').exists_notMem_of_length_lt_card (by omega)
      exact ih b hb hlt
  | @move S' a' v hva hleg _ ih =>
    exact ih (by simpa using hS)

/-- Corollary of `not_snakeWinsFrom_of_barrier`: a length-`L` barrier (`2 ≤ L < |V|`) shows
`G` is not snake-winnable. -/
theorem not_snakeWinnable_of_barrier {V : Type*} [Fintype V] {G : SimpleGraph V}
    {L : ℕ} (hL : 2 ≤ L) (hLcard : L < Fintype.card V)
    (hbarrier : ∀ S : SnakePos G, S.length = L → ∃ a : V, a ∉ S.verts ∧ ¬ SnakeWinsFrom G S a) :
    ¬ SnakeWinnable G := by
  intro hwin
  have h2 : 1 < Fintype.card V := by omega
  obtain ⟨a₀, a₁, hne⟩ := Fintype.exists_pair_of_one_lt_card h2
  have h1 := (snakeWinnable_iff_snakeWinsFrom.mp hwin) a₀ a₁ hne.symm
  exact not_snakeWinsFrom_of_barrier hLcard hbarrier (by simp; omega) h1

/-- If from `(S, a)` with `S.length < |V|` there is no legal move at all, the snake loses. -/
theorem not_snakeWinsFrom_of_stuck {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : SnakePos G} {a : V} (hlt : S.length < Fintype.card V)
    (hstuck : ∀ v : V, ¬ S.LegalMove v) : ¬ SnakeWinsFrom G S a := by
  intro hwin
  cases hwin with
  | win hlen => omega
  | eat ha hadj _ => exact hstuck a ⟨hadj, Or.inl ha⟩
  | move _ hleg _ => exact hstuck _ hleg

/-- **Eating-barrier helper**: if an invariant `P S a` implies `S.length < |V|`, is preserved
by non-eating moves, and forces a losing post-eat state upon eating `a`, then `P S a` implies
`¬ SnakeWinsFrom G S a`. -/
theorem not_snakeWinsFrom_of_invariant {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : SnakePos G → V → Prop)
    (hlt : ∀ S a, P S a → S.length < Fintype.card V)
    (heat : ∀ S a (ha : a ∉ S.verts) (hadj : G.Adj S.head a), P S a →
      ∃ a' : V, a' ∉ (S.eatStep a hadj ha).verts ∧ ¬ SnakeWinsFrom G (S.eatStep a hadj ha) a')
    (hmove : ∀ S a v, v ≠ a → ∀ (hleg : S.LegalMove v), P S a → P (S.moveStep v hleg) a)
    {S : SnakePos G} {a : V} (hP : P S a) : ¬ SnakeWinsFrom G S a := by
  intro hwin
  induction hwin with
  | @win S' a' hlen => exact absurd hlen (ne_of_lt (hlt S' a' hP))
  | @eat S' a' ha' hadj hnext _ =>
    obtain ⟨b, hb, hnot⟩ := heat S' a' ha' hadj hP
    exact hnot (hnext b hb)
  | @move S' a' v hva hleg _ ih =>
    exact ih (hmove S' a' v hva hleg hP)

/-! ### Section 2 Observations -/

/-- From any winning state `(S, a)`, there exists a Hamiltonian path in `G`. -/
theorem exists_hamPath_of_snakeWinsFrom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : SnakePos G} {a : V} (h : SnakeWinsFrom G S a) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian := by
  induction h with
  | @win S _ hlen =>
    exact ⟨S.head, S.tail, S.toWalk, S.toWalk_isHamiltonian hlen⟩
  | @eat S a ha hadj _ ih =>
    by_cases hfull : (S.eatStep a hadj ha).length = Fintype.card V
    · let S' := S.eatStep a hadj ha
      exact ⟨S'.head, S'.tail, S'.toWalk, S'.toWalk_isHamiltonian hfull⟩
    · have hlt : (S.eatStep a hadj ha).length < Fintype.card V :=
        lt_of_le_of_ne (S.eatStep a hadj ha).length_le_card hfull
      obtain ⟨b, hb⟩ := (S.eatStep a hadj ha).exists_notMem_of_length_lt_card hlt
      exact ih b hb
  | move _ _ _ ih => exact ih

/-- **Observation 2.2 (`obs: no Ham path`)**: if `G` (with `|V| ≥ 2`) does not contain a
Hamiltonian path, then `G` is not snake-winnable. -/
theorem not_snakeWinnable_of_no_hamPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V)
    (hno : ∀ u v : V, ∀ p : G.Walk u v, ¬ p.IsHamiltonian) : ¬ SnakeWinnable G := by
  intro hwin
  obtain ⟨a₀, a₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨u, v, p, hp⟩ :=
    exists_hamPath_of_snakeWinsFrom ((snakeWinnable_iff_snakeWinsFrom.mp hwin) a₀ a₁ hne.symm)
  exact hno u v p hp

/-- A snake segment of length `ℓ` (`1 ≤ ℓ ≤ n`) occupying `ℓ` consecutive vertices ending at
head `f headIdx` along an `n`-cycle `f : Fin n → V` (`3 ≤ n`). -/
@[expose] def cycleSnakePos {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) : SnakePos G where
  verts := (List.range ℓ).map fun j ↦
    f ⟨(headIdx.val + n - j % n) % n, Nat.mod_lt _ (by omega)⟩
  nonempty := by
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hval := congrArg Fin.val (hinj heq)
    simp only [Nat.mod_eq_of_lt (show i < n by omega),
      Nat.mod_eq_of_lt (show j < n by omega)] at hval
    by_cases hi' : i ≤ headIdx.val <;> by_cases hj' : j ≤ headIdx.val
    · have a1 : (headIdx.val + n - i) % n = headIdx.val - i := by
        have : headIdx.val + n - i = (headIdx.val - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have a2 : (headIdx.val + n - j) % n = headIdx.val - j := by
        have : headIdx.val + n - j = (headIdx.val - j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have a1 : (headIdx.val + n - i) % n = headIdx.val - i := by
        have : headIdx.val + n - i = (headIdx.val - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have a2 : (headIdx.val + n - j) % n = headIdx.val + n - j :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have a1 : (headIdx.val + n - i) % n = headIdx.val + n - i :=
        Nat.mod_eq_of_lt (by omega)
      have a2 : (headIdx.val + n - j) % n = headIdx.val - j := by
        have : headIdx.val + n - j = (headIdx.val - j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have a1 : (headIdx.val + n - i) % n = headIdx.val + n - i :=
        Nat.mod_eq_of_lt (by omega)
      have a2 : (headIdx.val + n - j) % n = headIdx.val + n - j :=
        Nat.mod_eq_of_lt (by omega)
      omega
  isChain := by
    rw [List.isChain_iff_getElem]
    intro j hj
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    have hlt1 : j < n := by omega
    have hlt2 : j + 1 < n := by omega
    simp only [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    let p : Fin n := ⟨(headIdx.val + n - (j + 1)) % n, Nat.mod_lt _ (by omega)⟩
    have hstep : (⟨(p.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(headIdx.val + n - j) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext
      simp only [p, Nat.mod_add_mod]
      have : headIdx.val + n - (j + 1) + 1 = headIdx.val + n - j := by omega
      rw [this]
    exact (hstep ▸ hadj p).symm

/-- Modular index identity used when advancing `cycleSnakePos` by one step. -/
private theorem cycle_shift_mod {n h j : ℕ} (hh : h < n) (hj : j + 1 < n) :
    ((h + 1) % n + n - (j + 1) % n) % n = (h + n - j % n) % n := by
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega : j < n)]
  by_cases hlt : h + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have : h + 1 + n - (j + 1) = h + n - j := by omega
    rw [this]
  · have heq : h + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.zero_add]
    have h2 : h + n - j = (n - (j + 1)) + n := by omega
    rw [h2, Nat.add_mod_right]

/-- Head of `cycleSnakePos` is `f headIdx`. -/
theorem cycleSnakePos_head {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    (cycleSnakePos hn f hinj hadj headIdx ℓ hℓ1 hℓn).head = f headIdx := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨k, rfl⟩
  simp only [SnakePos.head, cycleSnakePos, List.range_succ_eq_map, List.map_cons,
    List.head_cons, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt headIdx.isLt]

/-- Length of `cycleSnakePos` is `ℓ`. -/
theorem cycleSnakePos_length {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    (cycleSnakePos hn f hinj hadj headIdx ℓ hℓ1 hℓn).length = ℓ := by
  simp [SnakePos.length, cycleSnakePos]

/-- Vertex list of `cycleSnakePos`. -/
theorem cycleSnakePos_verts {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    (cycleSnakePos hn f hinj hadj headIdx ℓ hℓ1 hℓn).verts =
      (List.range ℓ).map (fun j ↦ f ⟨(headIdx.val + n - j % n) % n, Nat.mod_lt _ (by omega)⟩) :=
  rfl

/-- A length-`1` `cycleSnakePos` coincides with `SnakePos.singleton`. -/
theorem cycleSnakePos_one {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) :
    cycleSnakePos hn f hinj hadj headIdx 1 (le_refl 1) (by omega) =
      SnakePos.singleton G (f headIdx) := by
  apply SnakePos.ext
  simp [SnakePos.singleton, cycleSnakePos, Nat.mod_eq_of_lt headIdx.isLt]

/-- Advancing `cycleSnakePos` by one step along the cycle gives `cycleSnakePos` at `headIdx + 1`. -/
theorem cycleSnakePos_advance {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓlt : ℓ < n) :
    let S := cycleSnakePos hn f hinj hadj headIdx ℓ hℓ1 (by omega)
    let nextIdx : Fin n := ⟨(headIdx.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    f nextIdx ∉ S.verts ∧ G.Adj S.head (f nextIdx) ∧
      (∀ (hnot : f nextIdx ∉ S.verts) (ha : G.Adj S.head (f nextIdx)),
        S.eatStep (f nextIdx) ha hnot =
          cycleSnakePos hn f hinj hadj nextIdx (ℓ + 1) (by omega) (by omega)) ∧
      (∀ (hleg : S.LegalMove (f nextIdx)),
        S.moveStep (f nextIdx) hleg =
          cycleSnakePos hn f hinj hadj nextIdx ℓ hℓ1 (by omega)) := by
  intro S nextIdx
  have hhead : S.head = f headIdx := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨k, rfl⟩
    simp only [S, SnakePos.head, cycleSnakePos, List.range_succ_eq_map, List.map_cons,
      List.head_cons, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt headIdx.isLt]
  have hadj' : G.Adj S.head (f nextIdx) := hhead ▸ hadj headIdx
  have hnot : f nextIdx ∉ S.verts := by
    simp only [S, cycleSnakePos, List.mem_map, List.mem_range, not_exists, not_and]
    intro j hj heq
    have hval := congrArg Fin.val (hinj heq)
    simp only [nextIdx, Nat.mod_eq_of_lt (show j < n by omega)] at hval
    have h1lt := headIdx.isLt
    by_cases htop : headIdx.val + 1 < n
    · rw [Nat.mod_eq_of_lt htop] at hval
      by_cases hj' : j ≤ headIdx.val
      · have a1 : (headIdx.val + n - j) % n = headIdx.val - j := by
          have : headIdx.val + n - j = (headIdx.val - j) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have a1 : (headIdx.val + n - j) % n = headIdx.val + n - j :=
          Nat.mod_eq_of_lt (by omega)
        omega
    · have htop' : headIdx.val + 1 = n := by omega
      rw [htop', Nat.mod_self] at hval
      have a1 : (headIdx.val + n - j) % n = headIdx.val - j := by
        have : headIdx.val + n - j = (headIdx.val - j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨hnot, hadj', ?_, ?_⟩
  · intro _ _
    apply SnakePos.ext
    simp only [SnakePos.eatStep_verts, S, cycleSnakePos, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · congr 1
      ext
      simp [nextIdx]
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      congr 1
      ext
      exact (cycle_shift_mod headIdx.isLt (by omega)).symm
  · intro _
    apply SnakePos.ext
    simp only [SnakePos.moveStep_verts, S, cycleSnakePos]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨k, rfl⟩
    have hdl : (List.range (k + 1)).dropLast = List.range k := by
      rw [List.range_succ, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_singleton, List.append_nil]
    rw [← List.map_dropLast, hdl, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · congr 1
      ext
      simp [nextIdx]
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      congr 1
      ext
      exact (cycle_shift_mod headIdx.isLt (by omega)).symm

/-- Advancing a full-cycle snake (`ℓ = n ≥ 3`) by a type-`γ` move to its tail rotates it by
one step along the cycle. -/
theorem cycleSnakePos_gamma {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (headIdx : Fin n) :
    let S := cycleSnakePos hn f hinj hadj headIdx n (by omega) (le_refl n)
    let nextIdx : Fin n := ⟨(headIdx.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    S.tail = f nextIdx ∧ S.LegalMove (f nextIdx) ∧
      ∀ (hleg : S.LegalMove (f nextIdx)),
        S.moveStep (f nextIdx) hleg =
          cycleSnakePos hn f hinj hadj nextIdx n (by omega) (le_refl n) := by
  intro S nextIdx
  have htail : S.tail = f nextIdx := by
    have hlast : S.verts.getLast S.nonempty =
        S.verts[n - 1]'(by simp [S, cycleSnakePos]; omega) := by
      rw [List.getLast_eq_getElem]
      congr 1
      simp [S, cycleSnakePos]
    change S.verts.getLast S.nonempty = f nextIdx
    rw [hlast]
    simp only [S, cycleSnakePos, List.getElem_map, List.getElem_range]
    congr 1
    ext
    simp only [nextIdx, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    have : headIdx.val + n - (n - 1) = headIdx.val + 1 := by omega
    rw [this]
  have hleg : S.LegalMove (f nextIdx) := by
    refine ⟨?_, Or.inr ⟨by simp [S, cycleSnakePos_length]; omega, htail.symm⟩⟩
    rw [cycleSnakePos_head]
    exact hadj headIdx
  refine ⟨htail, hleg, fun _ ↦ ?_⟩
  apply SnakePos.ext
  simp only [SnakePos.moveStep_verts, S, cycleSnakePos]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, hk⟩
  have hdl : (List.range n).dropLast = List.range k := by
    rw [hk, List.range_succ, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast_singleton, List.append_nil]
  have hr : List.range n = 0 :: (List.range k).map Nat.succ := by
    rw [hk, List.range_succ_eq_map]
  rw [← List.map_dropLast, hdl]
  conv_rhs => rw [hr, List.map_cons, List.map_map]
  congr 1
  · congr 1
    ext
    simp [nextIdx]
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    congr 1
    ext
    exact (cycle_shift_mod headIdx.isLt (by omega)).symm

/-- Snake winning strategy along a Hamiltonian cycle indexed by `f : Fin (Fintype.card V) ≃ V`. -/
private theorem snakeWinsFrom_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V)
    (hadj : ∀ i : Fin (Fintype.card V),
      G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)) :
    ∀ (rem : ℕ) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ Fintype.card V),
      Fintype.card V - ℓ = rem →
      ∀ (headIdx : Fin (Fintype.card V)) (a : V),
        a ∉ (cycleSnakePos hcard f f.injective hadj headIdx ℓ hℓ1 hℓn).verts →
        SnakeWinsFrom G (cycleSnakePos hcard f f.injective hadj headIdx ℓ hℓ1 hℓn) a := by
  intro rem
  induction rem with
  | zero =>
    intro ℓ hℓ1 hℓn hrem headIdx a _
    exact SnakeWinsFrom.win (by simp [SnakePos.length, cycleSnakePos]; omega)
  | succ r ih =>
    intro ℓ hℓ1 hℓn hrem headIdx a ha
    have hℓlt : ℓ < Fintype.card V := by omega
    let n := Fintype.card V
    let target : Fin n := f.symm a
    have hwalk : ∀ (d : ℕ) (hIdx : Fin n),
        (target.val + n - hIdx.val) % n = d →
        a ∉ (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn).verts →
        SnakeWinsFrom G (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn) a := by
      intro d
      induction d with
      | zero =>
        intro hIdx hd ha'
        have hEq : hIdx = target := by
          ext
          by_cases hle : hIdx.val ≤ target.val
          · have : (target.val + n - hIdx.val) % n = target.val - hIdx.val := by
              have h1 : target.val + n - hIdx.val = (target.val - hIdx.val) + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have : (target.val + n - hIdx.val) % n = target.val + n - hIdx.val :=
              Nat.mod_eq_of_lt (by omega)
            omega
        have hmem : a ∈ (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn).verts := by
          have : (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn).head = a := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨k, rfl⟩
            simp only [SnakePos.head, cycleSnakePos, List.range_succ_eq_map, List.map_cons,
              List.head_cons, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, hEq, target]
            have hmod : (f.symm a).val % Fintype.card V = (f.symm a).val :=
              Nat.mod_eq_of_lt (f.symm a).isLt
            simp [hmod]
          exact this ▸ SnakePos.head_mem _
        exact absurd hmem ha'
      | succ d' ihd =>
        intro hIdx hd ha'
        obtain ⟨hnot, hadj', heatEq, hmoveEq⟩ :=
          cycleSnakePos_advance hcard f f.injective hadj hIdx ℓ hℓ1 hℓlt
        let nextIdx : Fin n := ⟨(hIdx.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        by_cases hhit : f nextIdx = a
        · have hadj_a : G.Adj (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn).head a :=
            hhit ▸ hadj'
          refine SnakeWinsFrom.eat ha' hadj_a fun a' ha'' ↦ ?_
          have hEqS : (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn).eatStep a hadj_a
              ha' = cycleSnakePos hcard f f.injective hadj nextIdx (ℓ + 1)
              (by omega) (by omega) := by
            apply SnakePos.ext
            have h1 := congrArg SnakePos.verts (heatEq hnot hadj')
            simp only [SnakePos.eatStep_verts] at h1 ⊢
            rw [← hhit]
            exact h1
          rw [hEqS]
          exact ih (ℓ + 1) (by omega) (by omega) (by omega) nextIdx a' (hEqS ▸ ha'')
        · have hleg : (cycleSnakePos hcard f f.injective hadj hIdx ℓ hℓ1 hℓn).LegalMove
              (f nextIdx) := ⟨hadj', Or.inl hnot⟩
          refine SnakeWinsFrom.move hhit hleg ?_
          rw [hmoveEq hleg]
          have hd' : (target.val + n - nextIdx.val) % n = d' := by
            have h1 : (target.val + n - nextIdx.val) % n =
                (target.val + n - hIdx.val + n - 1) % n := by
              by_cases hlt : hIdx.val + 1 < n
              · have hnv : nextIdx.val = hIdx.val + 1 := Nat.mod_eq_of_lt hlt
                rw [hnv]
                have : target.val + n - hIdx.val + n - 1 = (target.val + n - (hIdx.val + 1)) + n :=
                  by omega
                rw [this, Nat.add_mod_right]
              · have heq : hIdx.val + 1 = n := by omega
                have hnv : nextIdx.val = 0 := by simp [nextIdx, heq]
                rw [hnv, Nat.sub_zero, Nat.add_mod_right]
                have : target.val + n - hIdx.val + n - 1 = target.val + n := by omega
                rw [this, Nat.add_mod_right]
            rw [h1]
            have hlt_mod : d' + 1 < n := hd ▸ Nat.mod_lt _ (by omega)
            have h2 : (target.val + n - hIdx.val + n - 1) % n =
                ((target.val + n - hIdx.val) % n + n - 1) % n := by
              have hdiv := Nat.div_add_mod (target.val + n - hIdx.val) n
              have : target.val + n - hIdx.val + n - 1 =
                  n * ((target.val + n - hIdx.val) / n) +
                  ((target.val + n - hIdx.val) % n + n - 1) := by omega
              rw [this, Nat.mul_add_mod]
            rw [h2, hd]
            have : d' + 1 + n - 1 = d' + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have ha'' : a ∉ (cycleSnakePos hcard f f.injective hadj nextIdx ℓ hℓ1 hℓn).verts := by
            rw [← hmoveEq hleg, SnakePos.moveStep_verts, List.mem_cons, not_or]
            exact ⟨Ne.symm hhit, fun hm ↦ ha' (List.dropLast_sublist _ |>.subset hm)⟩
          exact ihd nextIdx hd' ha''
    exact hwalk ((target.val + n - headIdx.val) % n) headIdx rfl ha

/-- **Observation 2.3 (`obs: ham-win`)**: if `G` is Hamiltonian (on a finite vertex set with
`|V| ≥ 3`), then `G` is snake-winnable. -/
theorem snakeWinnable_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hham : G.IsHamiltonian) : SnakeWinnable G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨p, hp⟩ := hham.exists_isHamiltonianCycle v₀
  have hlen : p.length = Fintype.card V :=
    (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hp).2
  have hsup_len : p.support.tail.length = Fintype.card V := by
    rw [List.length_tail, p.length_support, hlen, Nat.add_sub_cancel]
  have hnd : p.support.tail.Nodup := hp.isCycle.support_nodup
  let g : Fin (Fintype.card V) → V := fun i ↦ p.support.tail[i.val]'(by omega)
  have hginj : Function.Injective g := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  let f : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp⟩)
  have hch_all : p.support.IsChain G.Adj := p.isChain_adj_support
  have hget_tail : ∀ (i : ℕ) (hi : i < Fintype.card V),
      p.support.tail[i]'(by omega) = p.support[i + 1]'(by rw [p.length_support, hlen]; omega) := by
    intro i hi
    exact List.getElem_tail (by omega)
  have hlast_eq : p.support[Fintype.card V]'(by rw [p.length_support, hlen]; omega) =
      p.support[0]'(by rw [p.length_support, hlen]; omega) := by
    have h1 : p.support[p.length]'(by rw [p.length_support]; omega) = v₀ := by
      rw [← Walk.getVert_eq_support_getElem p (le_refl p.length), Walk.getVert_length]
    have h0 : p.support[0]'(by rw [p.length_support]; omega) = v₀ := by
      rw [← Walk.getVert_eq_support_getElem p (Nat.zero_le _), Walk.getVert_zero]
    simpa [hlen] using h1.trans h0.symm
  have hadj : ∀ i : Fin (Fintype.card V),
      G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    change G.Adj (p.support.tail[i.val]'(by omega))
      (p.support.tail[(i.val + 1) % Fintype.card V]'(by
        rw [hsup_len]; exact Nat.mod_lt _ (by omega)))
    rw [hget_tail i.val i.isLt, hget_tail _ (Nat.mod_lt _ (by omega))]
    by_cases hlt : i.val + 1 < Fintype.card V
    · simp only [Nat.mod_eq_of_lt hlt]
      exact (List.isChain_iff_getElem.mp hch_all) (i.val + 1)
        (by rw [p.length_support, hlen]; omega)
    · have heq : i.val + 1 = Fintype.card V := by omega
      simp only [heq, Nat.mod_self, hlast_eq]
      exact (List.isChain_iff_getElem.mp hch_all) 0 (by rw [p.length_support, hlen]; omega)
  rw [snakeWinnable_iff_snakeWinsFrom]
  intro a₀ a₁ hne
  have hsingle : SnakePos.singleton G a₀ =
      cycleSnakePos hcard f f.injective hadj (f.symm a₀) 1 (by omega) (by omega) := by
    apply SnakePos.ext
    simp [SnakePos.singleton, cycleSnakePos, Nat.mod_eq_of_lt (f.symm a₀).isLt]
  rw [hsingle]
  refine snakeWinsFrom_cycle hcard f hadj (Fintype.card V - 1) 1 (by omega) (by omega) rfl
    (f.symm a₀) a₁ ?_
  rw [← hsingle, SnakePos.singleton_verts, List.mem_singleton]
  exact hne

/-- Auxiliary alternating-count lemma for a path in a bipartite graph with partition `X ∪ Y`. -/
theorem bipartite_path_card_diff_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hdisj : Disjoint X Y) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    (l : List V) (hnd : l.Nodup) (hch : l.IsChain G.Adj) :
    ((l.filter (· ∈ X)).length : ℤ) - ((l.filter (· ∈ Y)).length : ℤ) = 0 ∨
    ((l.filter (· ∈ X)).length : ℤ) - ((l.filter (· ∈ Y)).length : ℤ) = 1 ∨
    ((l.filter (· ∈ X)).length : ℤ) - ((l.filter (· ∈ Y)).length : ℤ) = -1 := by
  have hstrong : ∀ (l : List V), l.Nodup → l.IsChain G.Adj →
      (l = [] → (l.filter (· ∈ X)).length = (l.filter (· ∈ Y)).length) ∧
      (∀ x t, l = x :: t → x ∈ X →
        (l.filter (· ∈ X)).length = (l.filter (· ∈ Y)).length ∨
        (l.filter (· ∈ X)).length = (l.filter (· ∈ Y)).length + 1) ∧
      (∀ y t, l = y :: t → y ∈ Y →
        (l.filter (· ∈ Y)).length = (l.filter (· ∈ X)).length ∨
        (l.filter (· ∈ Y)).length = (l.filter (· ∈ X)).length + 1) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hch
      have hnd_t := (List.nodup_cons.mp hnd).2
      have hch_t : t.IsChain G.Adj := by
        cases t with
        | nil => exact List.isChain_nil
        | cons b r => exact (List.isChain_cons_cons.mp hch).2
      obtain ⟨ih0, ihX, ihY⟩ := ih hnd_t hch_t
      refine ⟨fun h ↦ absurd h (List.cons_ne_nil _ _), ?_, ?_⟩
      · intro x t' hEq hx
        injection hEq with ha ht
        subst ha ht
        have hxY : a ∉ Y := fun hY ↦ Finset.disjoint_left.mp hdisj hx hY
        simp only [List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte, hxY, List.length_cons]
        cases t with
        | nil => right; rfl
        | cons b r =>
          have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
          have hbY : b ∈ Y := by
            rcases hbip a b hab with ⟨_, hbY⟩ | ⟨haY, _⟩
            · exact hbY
            · exact absurd haY hxY
          rcases ihY b r rfl hbY with h | h <;> omega
      · intro y t' hEq hy
        injection hEq with ha ht
        subst ha ht
        have hyX : a ∉ X := fun hX ↦ Finset.disjoint_right.mp hdisj hy hX
        simp only [List.filter_cons, decide_eq_true_eq, hy, ↓reduceIte, hyX, List.length_cons]
        cases t with
        | nil => right; rfl
        | cons b r =>
          have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
          have hbX : b ∈ X := by
            rcases hbip a b hab with ⟨haX, _⟩ | ⟨_, hbX⟩
            · exact absurd haX hyX
            · exact hbX
          rcases ihX b r rfl hbX with h | h <;> omega
  obtain ⟨_, hX, hY⟩ := hstrong l hnd hch
  cases l with
  | nil => left; simp
  | cons a t =>
    rcases hcov a with haX | haY
    · rcases hX a t rfl haX with h | h <;> omega
    · rcases hY a t rfl haY with h | h <;> omega

/-- **Observation 2.4 (`obs: bipartite ham path`)**: for a finite bipartite graph with
bipartition `V = X ∪ Y`, if `||X| - |Y|| > 1`, then `G` is not snake-winnable. -/
theorem not_snakeWinnable_of_bipartite_imbalance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hdisj : Disjoint X Y)
    (hcov : X ∪ Y = Finset.univ)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    (himb : 1 < |(X.card : ℤ) - (Y.card : ℤ)|) : ¬ SnakeWinnable G := by
  have himb' : 1 < (X.card : ℤ) - (Y.card : ℤ) ∨ 1 < (Y.card : ℤ) - (X.card : ℤ) := by
    rcases lt_abs.mp himb with h | h
    · left; exact h
    · right; linarith
  have hcard : 2 ≤ Fintype.card V := by
    have hsum : X.card + Y.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    rcases himb' with h | h <;> omega
  refine not_snakeWinnable_of_no_hamPath hcard fun u v p hp ↦ ?_
  have hnd : p.support.Nodup := hp.isPath.support_nodup
  have hmem : ∀ w : V, w ∈ p.support := hp.mem_support
  have hXeq : (p.support.filter (· ∈ X)).length = X.card := by
    have hndX : (p.support.filter (· ∈ X)).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hndX]
    congr 1
    ext w
    simp [hmem w]
  have hYeq : (p.support.filter (· ∈ Y)).length = Y.card := by
    have hndY : (p.support.filter (· ∈ Y)).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hndY]
    congr 1
    ext w
    simp [hmem w]
  have hcov' : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w ↦ by
    have hm : w ∈ X ∪ Y := by rw [hcov]; exact Finset.mem_univ w
    exact Finset.mem_union.mp hm
  have hdiff := bipartite_path_card_diff_le_one hdisj hcov' hbip p.support hnd p.isChain_adj_support
  rw [hXeq, hYeq] at hdiff
  rcases hdiff with h | h | h <;> rcases himb' with hi | hi <;> omega

/-- **Observation 2.5 (`obs: degree_one`)**: for a finite graph `G` with `|V| ≥ 3`, if there is
a vertex `v` of degree `1`, then `G` is not snake-winnable. -/
theorem not_snakeWinnable_of_degree_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V) {v : V} (hdeg : G.degree v = 1) :
    ¬ SnakeWinnable G := by
  intro hwin
  have hne_exists : ∃ w : V, w ≠ v := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    by_cases hav : a = v
    · exact ⟨b, hav ▸ hab.symm⟩
    · exact ⟨a, hav⟩
  obtain ⟨w, hwv⟩ := hne_exists
  have hstart : SnakeWinsFrom G (SnakePos.singleton G w) v :=
    (snakeWinnable_iff_snakeWinsFrom.mp hwin) w v hwv.symm
  have hcard_nb : (G.neighborFinset v).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_nb
  refine not_snakeWinsFrom_of_invariant (fun S a ↦ S.length = 1 ∧ a = v)
    (fun S _ hP ↦ by omega)
    (fun S a ha hadj hP ↦ ?_)
    (fun S a x _ hleg hP ↦ ⟨by simpa using hP.1, hP.2⟩)
    (⟨SnakePos.singleton_length w, rfl⟩ : (SnakePos.singleton G w).length = 1 ∧ v = v) hstart
  rcases hP with ⟨hlen1, ha_eq⟩
  have hlen2 : (S.eatStep a hadj ha).length = 2 := by simp [hlen1]
  obtain ⟨b, hb⟩ := (S.eatStep a hadj ha).exists_notMem_of_length_lt_card (by omega)
  refine ⟨b, hb, not_snakeWinsFrom_of_stuck (by omega) fun z hz ↦ ?_⟩
  have hz_adj : G.Adj v z := by simpa [SnakePos.eatStep_head, ha_eq] using hz.1
  have hz_u : z = u := by
    have hm : z ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v z).mpr hz_adj
    rw [hu_eq, Finset.mem_singleton] at hm
    exact hm
  have hhead_u : S.head = u := by
    have hm : S.head ∈ G.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset G v S.head).mpr (ha_eq ▸ hadj).symm
    rw [hu_eq, Finset.mem_singleton] at hm
    exact hm
  rcases hz.2 with hnot | ⟨h3, _⟩
  · apply hnot
    simp only [SnakePos.eatStep_verts, List.mem_cons]
    right
    rw [hz_u, ← hhead_u]
    exact S.head_mem
  · omega

/-! ### Non-vacuity witnesses -/

/-- The complete graph `K₃` is snake-winnable (non-vacuity witness for `SnakeWinnable` and
Observation 2.3). -/
theorem snakeWinnable_completeGraph_fin3 : SnakeWinnable (⊤ : SimpleGraph (Fin 3)) := by
  refine snakeWinnable_of_isHamiltonian (by simp) ?_
  intro _
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons (v := (1 : Fin 3)) (by decide)
      (Walk.cons (v := (2 : Fin 3)) (by decide)
        (Walk.cons (v := (0 : Fin 3)) (by decide) Walk.nil))
  refine ⟨0, c, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩

/-- The 3-vertex path `P₃` is not snake-winnable (non-vacuity witness for Observations 2.4–2.5). -/
theorem not_snakeWinnable_path3 :
    ¬ SnakeWinnable (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}) := by
  classical
  refine not_snakeWinnable_of_degree_one (by simp) (v := (0 : Fin 3)) ?_
  decide

end Papers.arxiv_2506_21281
