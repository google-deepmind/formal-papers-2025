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

public import Papers.arxiv_2506_21281.GridInstance
import CslibFrontier.Computability.Geometry.Orthogonal.PointPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.List.Nodup

/-!
# Polynomial-Time Reduction from Grid Hamiltonian Cycle to Grid Snake (Theorem 3.7)

This module formalizes the reduction from `GridHamCycle` to `GridSnake` in Section 3 /
Appendix B (`thm: NP-hard grid`) of Graafsma, Manthey, and Skopalik, *Playing Snake on a Graph*.

Given a grid graph `G = (V, E)`:
* If `|V|` is odd, `|V| < 4`, or the rightmost vertex `v = (x, y)` on the top row of `G` has
  `u = (x - 1, y) ∉ V`, then `G` cannot be Hamiltonian, and the reduction outputs the 3-vertex
  path `P₃`, which is not snake-winnable.
* Otherwise, we attach a 13-vertex odd grid gadget `W` strictly above the top row of `G`
  (connecting to `V` solely via `{(x - 1, y), (x - 1, y + 1)}` and `{(x, y), (x, y + 1)}`)
  containing a 4-cycle `(v₁, v₂, v₃, v₄)` whose vertices `v₂` and `v₄` both have degree `2`
  in `G' = G ∪ W`. By Corollary 3.6 (`snakeWinnable_iff_hasSpanningTheta_of_grid_odd`),
  `G'` is snake-winnable if and only if `G'` contains a spanning `Θ(|V'| - 3, 2, 2)`, which holds
  if and only if `G` is Hamiltonian.

## Main definitions

* `Papers.arxiv_2506_21281.topRightVertex`: rightmost point on the top row of a grid instance.
* `Papers.arxiv_2506_21281.snakeGadgetOffsets`: the 13-vertex odd grid gadget offsets.
* `Papers.arxiv_2506_21281.toGridSnake`: polynomial-time reduction `GridHamCycle → GridSnake`.

## Main results

* `Papers.arxiv_2506_21281.computableInPolyTime_toGridSnake`: native polynomial-time
  computability of `toGridSnake` under `encGridGraphInstance`.
* `Papers.arxiv_2506_21281.toGridSnake_mem_GridSnake_iff`: exact yes/no equivalence
  `toGridSnake L ∈ GridSnake ↔ L ∈ GridHamCycle`.
* `Papers.arxiv_2506_21281.polyTimeReducible_GridHamCycle_GridSnake`: `GridHamCycle ≤ₚ GridSnake`.
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### Top-right vertex and 13-vertex odd grid gadget -/

/-- Find the rightmost point on the top row (lexicographic maximum in `(y, x)`) of a list of
integer grid points. -/
@[expose] def topRightVertex (V : List (ℤ × ℤ)) : Option (ℤ × ℤ) :=
  V.find? fun p => V.all fun q => decide (q.2 < p.2 ∨ (q.2 = p.2 ∧ q.1 ≤ p.1))

/-- Every nonempty list of grid points has a top-right vertex found by `topRightVertex`. -/
theorem topRightVertex_isSome_of_ne_nil {V : List (ℤ × ℤ)} (hne : V ≠ []) :
    (topRightVertex V).isSome = true := by
  have hex : ∃ m ∈ V, ∀ q ∈ V, q.2 < m.2 ∨ (q.2 = m.2 ∧ q.1 ≤ m.1) := by
    induction V with
    | nil => exact absurd rfl hne
    | cons a t ih =>
      cases t with
      | nil =>
        refine ⟨a, by simp, fun q hq => ?_⟩
        rw [List.mem_singleton] at hq
        subst hq; exact Or.inr ⟨rfl, le_rfl⟩
      | cons b t' =>
        obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil b t')
        by_cases ha : m.2 < a.2 ∨ (m.2 = a.2 ∧ m.1 ≤ a.1)
        · refine ⟨a, by simp, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqt
          · exact Or.inr ⟨rfl, le_rfl⟩
          · have := hmax q hqt; omega
        · refine ⟨m, List.mem_cons_of_mem a hm, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqt
          · omega
          · exact hmax q hqt
  obtain ⟨m, hm, hmax⟩ := hex
  cases h : topRightVertex V with
  | some _ => rfl
  | none =>
    rw [topRightVertex, List.find?_eq_none] at h
    have hm' := h m hm
    have hall : (V.all fun q => decide (q.2 < m.2 ∨ (q.2 = m.2 ∧ q.1 ≤ m.1))) = true :=
      List.all_eq_true.mpr fun q hq => decide_eq_true (hmax q hq)
    exact absurd hall hm'

/-- If `topRightVertex V = some v`, then `v ∈ V` and every `q ∈ V` satisfies `q.2 < v.2` or
`q.2 = v.2 ∧ q.1 ≤ v.1`. -/
theorem topRightVertex_spec {V : List (ℤ × ℤ)} {v : ℤ × ℤ} (h : topRightVertex V = some v) :
    v ∈ V ∧ ∀ q ∈ V, q.2 < v.2 ∨ (q.2 = v.2 ∧ q.1 ≤ v.1) := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.all_eq_true] at hpred
  exact ⟨hmem, fun q hq => of_decide_eq_true (hpred q hq)⟩

/-- The 13 relative integer offsets of the odd grid gadget attached above `u = (x - 1, y)` and
`v = (x, y)`. The 4-cycle `(v₁, v₂, v₃, v₄)` is placed at `(1, 1), (2, 1), (2, 2), (1, 2)`,
where `v₂` and `v₄` both have degree `2` in `G'` with exact neighbor set `{v₁, v₃}`. -/
@[expose] def snakeGadgetOffsets : List (ℤ × ℤ) :=
  [(-1, 1), (-1, 2), (-1, 3), (0, 3), (0, 4), (1, 4), (2, 4),
   (2, 3), (2, 2), (2, 1), (1, 2), (1, 1), (0, 1)]

/-- Trivial non-winnable odd grid graph `P₃` emitted on invalid / non-Hamiltonian inputs. -/
@[expose] def noInstanceP3 : GridGraphInstance :=
  [(0, 0), (1, 0), (2, 0)]

/-- The polynomial-time reduction from `GridHamCycle` to `GridSnake` (Theorem 3.7). -/
@[expose] def toGridSnake (L : GridGraphInstance) : GridGraphInstance :=
  let V := dedupFirst L
  let opt := topRightVertex V
  let v := opt.getD (0, 0)
  if decide (4 ≤ V.length ∧ V.length % 2 = 0) && opt.isSome && V.contains (v.1 - 1, v.2) then
    V ++ snakeGadgetOffsets.map fun δ => (v.1 + δ.1, v.2 + δ.2)
  else
    noInstanceP3

/-- Helper: attaching the 13 translated gadget points to a pair `(V, v)` is polytime. -/
private theorem computableInPolyTime_attachGadget :
    ComputableInPolyTime
      (fun p : GridGraphInstance × (ℤ × ℤ) =>
        p.1 ++ snakeGadgetOffsets.map fun δ => (p.2.1 + δ.1, p.2.2 + δ.2))
      (encPair encGridGraphInstance encPoint) encGridGraphInstance := by
  rw [encGridGraphInstance_eq_encRoute]
  unfold encRoute encPoint
  refine ComputableInPolyTime.listAppend' (ComputableInPolyTime.fst _ _) ?_
  refine ComputableInPolyTime.mapConst
    (f := fun (p : List (ℤ × ℤ) × (ℤ × ℤ)) (δ : ℤ × ℤ) => (p.2.1 + δ.1, p.2.2 + δ.2))
    snakeGadgetOffsets fun δ _ => ?_
  fun_prop

/-- `toGridSnake` is computable in native polynomial time under `encGridGraphInstance`. -/
@[fun_prop]
theorem computableInPolyTime_toGridSnake :
    ComputableInPolyTime toGridSnake encGridGraphInstance encGridGraphInstance := by
  have hdedup : ComputableInPolyTime (dedupFirst (α := ℤ × ℤ))
      encGridGraphInstance encGridGraphInstance :=
    computableInPolyTime_dedupFirst encPoint
  have htr : ComputableInPolyTime (fun V : GridGraphInstance => topRightVertex V)
      encGridGraphInstance (encOption encPoint) := by
    rw [encGridGraphInstance_eq_encRoute]
    unfold topRightVertex encRoute encPoint
    fun_prop
  have hget : ComputableInPolyTime (fun V : GridGraphInstance => (topRightVertex V).getD (0, 0))
      encGridGraphInstance encPoint := by
    have h0 : ComputableInPolyTime (fun _ : GridGraphInstance => ((0 : ℤ), (0 : ℤ)))
        encGridGraphInstance encPoint := ComputableInPolyTime.const _
    exact ComputableInPolyTime.optionGetDWithInput htr h0
  have hcond : ComputableInPolyTime
      (fun V : GridGraphInstance =>
        decide (4 ≤ V.length ∧ V.length % 2 = 0) && (topRightVertex V).isSome &&
          V.contains (((topRightVertex V).getD (0, 0)).1 - 1, ((topRightVertex V).getD (0, 0)).2))
      encGridGraphInstance encBool := by
    have hcond1 : ComputableInPolyTime
        (fun V : GridGraphInstance => decide (4 ≤ V.length ∧ V.length % 2 = 0))
        encGridGraphInstance encBool := by
      have hEq : (fun V : GridGraphInstance => decide (4 ≤ V.length ∧ V.length % 2 = 0)) =
          (fun V => decide (4 ≤ V.length) &&
            (List.range V.length).any (fun k => decide (k + k = V.length))) := by
        funext V
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨h4, hmod⟩
          exact ⟨h4, V.length / 2, by omega, by omega⟩
        · rintro ⟨h4, k, _, hk⟩
          exact ⟨h4, by omega⟩
      rw [hEq]
      have hlen : ComputableInPolyTime (fun V : GridGraphInstance => V.length)
          encGridGraphInstance encUnary := by
        rw [encGridGraphInstance_eq_encRoute]; unfold encRoute; fun_prop
      have h4 : ComputableInPolyTime (fun V : GridGraphInstance => decide (4 ≤ V.length))
          encGridGraphInstance encBool := by
        have hc4 : ComputableInPolyTime (fun _ : GridGraphInstance => (4 : ℕ))
            encGridGraphInstance encUnary := ComputableInPolyTime.const 4
        exact ComputableInPolyTime.unary_le.comp (hc4.prod hlen)
      have hev : ComputableInPolyTime
          (fun V : GridGraphInstance =>
            (List.range V.length).any (fun k => decide (k + k = V.length)))
          encGridGraphInstance encBool := by
        have hrange : ComputableInPolyTime (fun V : GridGraphInstance => List.range V.length)
            encGridGraphInstance (encList encUnary) :=
          ComputableInPolyTime.range.comp hlen
        have htest : ComputableInPolyTime
            (fun p : GridGraphInstance × ℕ => decide (p.2 + p.2 = p.1.length))
            (encPair encGridGraphInstance encUnary) encBool := by
          have hadd : ComputableInPolyTime (fun p : GridGraphInstance × ℕ => p.2 + p.2)
              (encPair encGridGraphInstance encUnary) encUnary :=
            ComputableInPolyTime.unary_add.comp
              ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.snd _ _))
          exact ComputableInPolyTime.decide_eq' hadd (hlen.comp (ComputableInPolyTime.fst _ _))
        exact ComputableInPolyTime.anyWithInput hrange htest
      exact ComputableInPolyTime.bool_and.comp (h4.prod hev)
    have hsome : ComputableInPolyTime (fun V : GridGraphInstance => (topRightVertex V).isSome)
        encGridGraphInstance encBool :=
      ComputableInPolyTime.optionIsSome htr
    have hu : ComputableInPolyTime
        (fun V : GridGraphInstance =>
          (((topRightVertex V).getD (0, 0)).1 - 1, ((topRightVertex V).getD (0, 0)).2))
        encGridGraphInstance encPoint := by
      have hsub : ComputableInPolyTime (fun p : ℤ × ℤ => (p.1 - 1, p.2)) encPoint encPoint := by
        unfold encPoint; fun_prop
      exact hsub.comp hget
    have hcont : ComputableInPolyTime
        (fun V : GridGraphInstance =>
          V.contains (((topRightVertex V).getD (0, 0)).1 - 1, ((topRightVertex V).getD (0, 0)).2))
        encGridGraphInstance encBool :=
      ComputableInPolyTime.contains (encIn := encGridGraphInstance) (encA := encPoint)
        ComputableInPolyTime.id' hu
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hcond1.prod hsome)).prod hcont)
  have hstep : ComputableInPolyTime
      (fun V : GridGraphInstance =>
        let opt := topRightVertex V
        let v := opt.getD (0, 0)
        if decide (4 ≤ V.length ∧ V.length % 2 = 0) && opt.isSome &&
            V.contains (v.1 - 1, v.2) then
          V ++ snakeGadgetOffsets.map fun δ => (v.1 + δ.1, v.2 + δ.2)
        else
          noInstanceP3)
      encGridGraphInstance encGridGraphInstance :=
    ComputableInPolyTime.ite hcond
      (computableInPolyTime_attachGadget.comp (ComputableInPolyTime.id'.prod hget))
      (ComputableInPolyTime.const noInstanceP3)
  exact hstep.comp hdedup

/-! ### Helper lemmas for the correctness proof -/

/-- `noInstanceP3` is not snake-winnable (it is an odd grid graph on 3 vertices, which cannot
contain `Θ(0, 2, 2)` since a `Θ`-subgraph with two length-2 branches needs at least 4 vertices). -/
theorem noInstanceP3_not_mem_GridSnake : noInstanceP3 ∉ GridSnake := by
  intro hwin
  change SnakeWinnable noInstanceP3.toSimpleGraph at hwin
  have hverts : noInstanceP3.verts = [(0, 0), (1, 0), (2, 0)] := by
    change dedupFirst [(0, 0), (1, 0), (2, 0)] = _; decide
  have hcard : Fintype.card (Fin noInstanceP3.verts.length) = 3 := by
    simp [hverts]
  have htheta := (snakeWinnable_iff_hasSpanningTheta_of_grid_odd
    (isGridGraph_toSimpleGraph noInstanceP3)
    (by rw [hcard]; exact ⟨1, rfl⟩) (by omega)).mp hwin
  rw [hasSpanningTheta_two_two_iff] at htheta
  rcases htheta with ⟨u, v, x₁, x₂, P, huv, hx12, hx1P, hx2P, _, _, _, _, _, _, _⟩
  have hu1 : u ≠ x₁ := fun h => hx1P (h ▸ P.start_mem_support)
  have hu2 : u ≠ x₂ := fun h => hx2P (h ▸ P.start_mem_support)
  have hv1 : v ≠ x₁ := fun h => hx1P (h ▸ P.end_mem_support)
  have hv2 : v ≠ x₂ := fun h => hx2P (h ▸ P.end_mem_support)
  have hle : ({u, v, x₁, x₂} : Finset _).card ≤ Fintype.card (Fin noInstanceP3.verts.length) :=
    Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [huv, hu1, hu2]),
    Finset.card_insert_of_notMem (by simp [hv1, hv2]),
    Finset.card_pair hx12, hcard] at hle
  omega

/-- Auxiliary: if `v` is the top-right vertex of `V`, then every `q ∈ V` adjacent to `v` in
`intGridGraph` equals either `(v.1 - 1, v.2)` or `(v.1, v.2 - 1)`. -/
private theorem topRight_adj_cases {V : List (ℤ × ℤ)} {v q : ℤ × ℤ}
    (hmax : ∀ p ∈ V, p.2 < v.2 ∨ (p.2 = v.2 ∧ p.1 ≤ v.1))
    (hq : q ∈ V) (hadj : intGridGraph.Adj v q) :
    q = (v.1 - 1, v.2) ∨ q = (v.1, v.2 - 1) := by
  have hqmax := hmax q hq
  change (v.1 - q.1).natAbs + (v.2 - q.2).natAbs = 1 at hadj
  rcases v with ⟨vx, vy⟩; rcases q with ⟨qx, qy⟩
  simp only [Prod.mk.injEq] at hqmax hadj ⊢
  omega

private theorem mem_of_head?_eq_some {α : Type*} {l : List α} {x : α} (h : l.head? = some x) :
    x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h; simp

private theorem cycle_first_ne_rev_first {α : Type*} {G : SimpleGraph α} {v a b : α}
    {c : G.Walk v v} (hc : c.IsCycle) {hva : G.Adj v a} {q : G.Walk a v}
    (hce : c = .cons hva q) {hvb : G.Adj v b} {r : G.Walk b v}
    (hrev : c.reverse = .cons hvb r) : a ≠ b := by
  intro hab; subst hab
  have he1 : c.edges = s(v, a) :: q.edges := by rw [hce]; rfl
  have hlast : c.edges.reverse = s(v, a) :: r.edges := by
    rw [← Walk.edges_reverse, hrev]; rfl
  have hlen2 : 2 ≤ c.edges.length := by
    rw [Walk.length_edges]; have := hc.three_le_length; omega
  have hrev_cons : c.edges.reverse = q.edges.reverse ++ [s(v, a)] := by
    rw [he1, List.reverse_cons]
  have hne_q : q.edges.reverse ≠ [] := by
    intro h; have h0 := congrArg List.length h
    simp only [List.length_reverse, List.length_nil] at h0
    rw [he1, List.length_cons, h0] at hlen2; omega
  have hget := congrArg List.head? hlast
  rw [hrev_cons, List.head?_append_of_ne_nil _ hne_q] at hget
  have hmem : s(v, a) ∈ q.edges := List.mem_reverse.mp (mem_of_head?_eq_some hget)
  have hnd := hc.edges_nodup
  rw [he1, List.nodup_cons] at hnd
  exact hnd.1 hmem

/-- Auxiliary: in any cycle `c` of a graph `G`, the base vertex `v` has at least two distinct
neighbors in `G` (the first step of `c` and the first step of `c.reverse`). -/
private theorem exists_two_adj_of_isCycle {α : Type*} {G : SimpleGraph α} {v : α}
    {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ a b : α, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  cases hce : c with
  | nil => exact absurd hc.ne_nil (by simp [hce])
  | @cons _ a _ hva q =>
    cases hrev : c.reverse with
    | nil => exact absurd hc.reverse.ne_nil (by simp [hrev])
    | @cons _ b _ hvb r =>
      exact ⟨a, b, cycle_first_ne_rev_first hc hce hrev, hva, hvb⟩

/-- Auxiliary: if `v` has at most two neighbors in `G` (one of which is `u`), then any
Hamiltonian cycle of `G` yields a Hamiltonian path from `v` to `u`. -/
private theorem exists_hamPath_of_hamCycle_deg_two {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {v u : α}
    (hdeg : ∀ x : α, G.Adj v x → x = u ∨ ∀ y : α, G.Adj v y → y = u ∨ y = x)
    {v₀ : α} {c : G.Walk v₀ v₀} (hc : c.IsHamiltonianCycle) :
    ∃ p : G.Walk v u, p.IsPath ∧ ∀ x : α, x ∈ p.support := by
  have hv_mem : v ∈ c.support := hc.mem_support v
  let c' : G.Walk v v := c.rotate v hv_mem
  have hc'_cyc : c'.IsCycle := hc.toIsCycle.rotate hv_mem
  have hc'_cov : ∀ x : α, x ∈ c'.support := fun x =>
    (Walk.mem_support_rotate_iff c v hv_mem).mpr (hc.mem_support x)
  cases hce : c' with
  | nil => exact absurd hc'_cyc.ne_nil (by simp [hce])
  | @cons _ a _ hva q =>
    by_cases hau : a = u
    · subst hau
      have hq_path : q.IsPath := by
        have hnd := hc'_cyc.support_nodup
        rw [hce, Walk.support_cons, List.tail_cons] at hnd
        exact Walk.IsPath.mk' hnd
      refine ⟨q.reverse, hq_path.reverse, fun x => ?_⟩
      rw [Walk.support_reverse, List.mem_reverse]
      have hx := hc'_cov x
      rw [hce, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq
      · exact q.end_mem_support
      · exact hxq
    · have hc'rev_cyc : c'.reverse.IsCycle := hc'_cyc.reverse
      cases hrev : c'.reverse with
      | nil => exact absurd hc'rev_cyc.ne_nil (by simp [hrev])
      | @cons _ b _ hvb r =>
        have hba : a ≠ b := cycle_first_ne_rev_first hc'_cyc hce hrev
        have hbu : b = u := by
          rcases hdeg a hva with h1 | h2
          · exact absurd h1 hau
          · rcases h2 b hvb with hbu | hba'
            · exact hbu
            · exact absurd hba'.symm hba
        subst hbu
        have hr_path : r.IsPath := by
          have hnd := hc'rev_cyc.support_nodup
          rw [hrev, Walk.support_cons, List.tail_cons] at hnd
          exact Walk.IsPath.mk' hnd
        refine ⟨r.reverse, hr_path.reverse, fun x => ?_⟩
        rw [Walk.support_reverse, List.mem_reverse]
        have hx : x ∈ c'.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact hc'_cov x
        rw [hrev, Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact r.end_mem_support
        · exact hxr

/-- Auxiliary: if `v₂ ≠ v₄` both have all their neighbors inside `{v₁, v₃}`, then any simple
cycle `c` visiting both `v₂` and `v₄` has length at most `4`. -/
private theorem isCycle_length_le_four_of_deg_two_pair {α : Type*} {G : SimpleGraph α}
    {v₁ v₂ v₃ v₄ : α} (hv24 : v₂ ≠ v₄)
    (hn2 : ∀ z, G.Adj v₂ z → z = v₁ ∨ z = v₃)
    (hn4 : ∀ z, G.Adj v₄ z → z = v₁ ∨ z = v₃)
    {s : α} {c : G.Walk s s} (hc : c.IsCycle)
    (h2 : v₂ ∈ c.support) (h4 : v₄ ∈ c.support) :
    c.length ≤ 4 := by
  classical
  let c' : G.Walk v₂ v₂ := c.rotate v₂ h2
  have hc' : c'.IsCycle := hc.rotate h2
  have hlen : c'.length = c.length := Walk.length_rotate c v₂ h2
  have h4' : v₄ ∈ c'.support := (Walk.mem_support_rotate_iff c v₂ h2).mpr h4
  cases hce : c' with
  | nil => exact absurd hc'.ne_nil (by simp [hce])
  | @cons _ a _ hv2a q =>
    cases hrev : c'.reverse with
    | nil => exact absurd hc'.reverse.ne_nil (by simp [hrev])
    | @cons _ b _ hv2b r =>
      have hab : a ≠ b := cycle_first_ne_rev_first hc' hce hrev
      have hn4_ab : ∀ z, G.Adj v₄ z → z = a ∨ z = b := by
        intro z hz
        rcases hn2 a hv2a with rfl | rfl <;> rcases hn2 b hv2b with hbe | hbe
        · exact absurd hbe.symm hab
        · subst hbe; exact hn4 z hz
        · subst hbe; exact (hn4 z hz).symm
        · exact absurd hbe.symm hab
      have hq_path : q.IsPath := by
        have hnd := hc'.support_nodup
        rw [hce, Walk.support_cons, List.tail_cons] at hnd
        exact Walk.IsPath.mk' hnd
      have h4q : v₄ ∈ q.support := by
        rw [hce, Walk.support_cons, List.mem_cons] at h4'
        exact h4'.resolve_left hv24.symm
      let q₁ := q.takeUntil v₄ h4q
      let q₂ := q.dropUntil v₄ h4q
      have hq_eq : q₁.append q₂ = q := Walk.take_spec q h4q
      have hq_len : q₁.length + q₂.length = q.length := by
        rw [← Walk.length_append, hq_eq]
      have hq1_path : q₁.IsPath := hq_path.takeUntil h4q
      have hq2_path : q₂.IsPath := hq_path.dropUntil h4q
      have hq2_len : q₂.length ≤ 2 := by
        cases hq2e : q₂ with
        | nil => exact absurd rfl hv24.symm
        | @cons _ x _ hv4x q₂' =>
          have hx_ne_a : x ≠ a := by
            intro hxa; subst hxa
            have hnd := hq_path.support_nodup
            rw [← hq_eq, Walk.support_append, hq2e, Walk.support_cons, List.tail_cons,
              List.nodup_append] at hnd
            exact hnd.2.2 x q₁.start_mem_support x q₂'.start_mem_support rfl
          have hxb : x = b := (hn4_ab x hv4x).resolve_left hx_ne_a
          subst x
          have hqr : q.reverse.concat hv2a.symm = Walk.cons hv2b r := by
            have h1 : c'.reverse = q.reverse.concat hv2a.symm := by
              rw [hce, Walk.reverse_cons, Walk.concat_eq_append]
            exact h1.symm.trans hrev
          have hq2'_pos : 0 < q₂'.length := by
            by_contra h0
            have hEq := Walk.eq_of_length_eq_zero (by omega : q₂'.length = 0)
            exact G.loopless.irrefl v₂ (hEq ▸ hv2b)
          cases hq2r : q₂'.reverse with
          | nil =>
            have h0 : q₂'.length = 0 := by rw [← Walk.length_reverse, hq2r]; rfl
            omega
          | @cons _ y _ hv2y q2r' =>
            have hq_split : q = (q₁.append (Walk.cons hv4x Walk.nil)).append q₂' := by
              rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append, ← hq2e, hq_eq]
            have h1 : q.reverse = (Walk.cons hv2y q2r').append
                ((Walk.cons hv4x Walk.nil).reverse.append q₁.reverse) := by
              rw [hq_split, Walk.reverse_append, Walk.reverse_append, hq2r]
            have h2 : (q.reverse.concat hv2a.symm) =
                Walk.cons hv2y ((q2r'.append ((Walk.cons hv4x Walk.nil).reverse.append
                  q₁.reverse)).concat hv2a.symm) := by
              rw [h1, Walk.cons_append, Walk.concat_cons]
            have hsup : (Walk.cons hv2b r).support =
                (Walk.cons hv2y ((q2r'.append ((Walk.cons hv4x Walk.nil).reverse.append
                  q₁.reverse)).concat hv2a.symm)).support := by
              rw [← hqr, h2]
            have hyb : y = b := by
              have htail := congrArg List.tail hsup
              simp only [Walk.support_cons, List.tail_cons] at htail
              have hhead := congrArg (fun l : List α => l.head?) htail
              have hr_head : r.support.head? = some b := by
                cases hrs : r.support with
                | nil => exact absurd hrs (Walk.support_ne_nil r)
                | cons z _ =>
                  have := r.head_support; simp [hrs] at this; simp [this]
              have hy_head : ((q2r'.append ((Walk.cons hv4x Walk.nil).reverse.append
                  q₁.reverse)).concat hv2a.symm).support.head? = some y := by
                set w' := (q2r'.append ((Walk.cons hv4x Walk.nil).reverse.append
                  q₁.reverse)).concat hv2a.symm
                cases hws : w'.support with
                | nil => exact absurd hws (Walk.support_ne_nil w')
                | cons z _ =>
                  have := w'.head_support; simp [hws] at this; simp [this]
              rw [hr_head, hy_head] at hhead
              exact (Option.some.inj hhead).symm
            subst hyb
            have hq2r_path : (Walk.cons hv2y q2r').IsPath := by
              rw [← hq2r]
              have hp2 : (Walk.cons hv4x q₂').IsPath := hq2e ▸ hq2_path
              exact (Walk.IsPath.of_cons hp2).reverse
            have hq2r'_nil : q2r'.length = 0 := by
              cases q2r' with
              | nil => rfl
              | cons _ q2r'' =>
                have hnd := hq2r_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact absurd q2r''.end_mem_support hnd.2.1
            have hlen_rev : q₂'.length = (Walk.cons hv2y q2r').length := by
              rw [← hq2r, Walk.length_reverse]
            rw [Walk.length_cons, hlen_rev, Walk.length_cons, hq2r'_nil]
      have hq1_len : q₁.length ≤ 1 := by
        cases hq1r : q₁.reverse with
        | nil =>
          have : q₁.length = 0 := by rw [← Walk.length_reverse, hq1r]; rfl
          omega
        | @cons _ w _ hv4w q1r' =>
          have hw_ne_b : w ≠ b := by
            intro hwb; subst w
            cases hq2e : q₂ with
            | nil => exact absurd rfl hv24.symm
            | @cons _ x _ hv4x q₂' =>
              have hx_ne_a : x ≠ a := by
                intro hxa; subst hxa
                have hnd := hq_path.support_nodup
                rw [← hq_eq, Walk.support_append, hq2e, Walk.support_cons, List.tail_cons,
                  List.nodup_append] at hnd
                exact hnd.2.2 x q₁.start_mem_support x q₂'.start_mem_support rfl
              have hxb : x = b := (hn4_ab x hv4x).resolve_left hx_ne_a
              subst x
              have hnd := hq_path.support_nodup
              rw [← hq_eq, Walk.support_append, hq2e, Walk.support_cons, List.tail_cons,
                List.nodup_append] at hnd
              have hb_q1 : b ∈ q₁.support := by
                rw [← List.mem_reverse, ← Walk.support_reverse, hq1r, Walk.support_cons]
                exact List.mem_cons_of_mem _ q1r'.start_mem_support
              exact hnd.2.2 b hb_q1 b q₂'.start_mem_support rfl
          have hwa : w = a := (hn4_ab w hv4w).resolve_right hw_ne_b
          subst w
          have hq1r_path : (Walk.cons hv4w q1r').IsPath := hq1r ▸ hq1_path.reverse
          have hq1r'_nil : q1r'.length = 0 := by
            cases q1r' with
            | nil => rfl
            | cons _ q1r'' =>
              have hnd := hq1r_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnd
              exact absurd q1r''.end_mem_support hnd.2.1
          have hlen_rev : q₁.length = (Walk.cons hv4w q1r').length := by
            rw [← hq1r, Walk.length_reverse]
          rw [hlen_rev, Walk.length_cons, hq1r'_nil]
      have hc'_len : c'.length = q.length + 1 := by rw [hce, Walk.length_cons]
      omega

/-- Auxiliary: lift a walk in `G` whose entire support lies in `S` to a walk in `G.induce S`. -/
private def liftWalkInduce {α : Type*} {G : SimpleGraph α} {S : Set α} :
    ∀ {a b : α} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ z ∈ p.support, z ∈ S) → (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, Walk.nil, _, _, _ => Walk.nil
  | _, _, Walk.cons hxy q, ha, hb, hS =>
    let hy : _ ∈ S := hS _ (List.mem_cons_of_mem _ q.start_mem_support)
    Walk.cons (show (G.induce S).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hxy)
      (liftWalkInduce q hy hb fun z hz => hS z (List.mem_cons_of_mem _ hz))

private theorem support_liftWalkInduce {α : Type*} {G : SimpleGraph α} {S : Set α} :
    ∀ {a b : α} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ z ∈ p.support, z ∈ S),
      (liftWalkInduce p ha hb hS).support.map Subtype.val = p.support
  | _, _, Walk.nil, _, _, _ => rfl
  | _, _, Walk.cons hxy q, ha, hb, hS => by
    simp [liftWalkInduce, support_liftWalkInduce q _ hb]

/-- Auxiliary: if `p : G.Walk s t` is a simple path with `s ∉ S`, `t ∉ S`, `S` has at least one
vertex `x₀ ∉ {u, v}`, every vertex of `S` appears in `p.support`, and the only vertices of `S`
adjacent to `Sᶜ` are `u` and `v` (`u ≠ v`), then `G.induce S` has a Hamiltonian path from `u`
to `v`. -/
private theorem exists_induced_hamPath_of_two_entry_cut {α : Type*} {G : SimpleGraph α}
    {S : Set α} {u v x₀ : α} (huS : u ∈ S) (hvS : v ∈ S) (hx0S : x₀ ∈ S)
    (huv : u ≠ v) (hx0u : x₀ ≠ u) (hx0v : x₀ ≠ v)
    (hcut : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → x = u ∨ x = v)
    {s t : α} (hs : s ∉ S) (ht : t ∉ S)
    {p : G.Walk s t} (hp : p.IsPath) (hcov : ∀ x ∈ S, x ∈ p.support) :
    ∃ (q : (G.induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩), q.IsPath ∧ ∀ x : S, x ∈ q.support := by
  classical
  have hfirst_in_S : ∀ {a b : α} (w : G.Walk a b), a ∉ S → (∃ z ∈ w.support, z ∈ S) →
      u ∈ w.support ∨ v ∈ w.support := by
    intro a b w
    induction w with
    | nil =>
      intro ha ⟨z, hz, hzS⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact absurd hzS ha
    | @cons x y z hxy w' ih =>
      intro hx hex
      by_cases hy : y ∈ S
      · rcases hcut y hy x hx hxy.symm with rfl | rfl
        · exact Or.inl (List.mem_cons_of_mem _ w'.start_mem_support)
        · exact Or.inr (List.mem_cons_of_mem _ w'.start_mem_support)
      · rcases hex with ⟨m, hm, hmS⟩
        rw [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact absurd hmS hx
        · rcases ih hy ⟨m, hm', hmS⟩ with hu | hv
          · exact Or.inl (List.mem_cons_of_mem _ hu)
          · exact Or.inr (List.mem_cons_of_mem _ hv)
  have hordered : ∀ {s' t' : α} (hs' : s' ∉ S) (ht' : t' ∉ S) (p' : G.Walk s' t')
      (hp' : p'.IsPath) (hcov' : ∀ x ∈ S, x ∈ p'.support)
      (horder : v ∈ (p'.dropUntil u (hcov' u huS)).support),
      ∃ (q : (G.induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩), q.IsPath ∧ ∀ x : S, x ∈ q.support := by
    intro s' t' hs' ht' p' hp' hcov' horder
    set p₁ := p'.takeUntil u (hcov' u huS)
    set p_rest := p'.dropUntil u (hcov' u huS)
    set p₂ := p_rest.takeUntil v horder
    set p₃ := p_rest.dropUntil v horder
    have hspec1 : p₁.append p_rest = p' := Walk.take_spec p' (hcov' u huS)
    have hspec2 : p₂.append p₃ = p_rest := Walk.take_spec p_rest horder
    have hnd_all : p'.support.Nodup := hp'.support_nodup
    have hp1_path : p₁.IsPath := hp'.takeUntil (hcov' u huS)
    have hpr_path : p_rest.IsPath := hp'.dropUntil (hcov' u huS)
    have hp2_path : p₂.IsPath := hpr_path.takeUntil horder
    have hp3_path : p₃.IsPath := hpr_path.dropUntil horder
    -- Claim 1: no vertex of `p₁` except `u` lies in `S`.
    have hp1_out : ∀ z ∈ p₁.support, z ∈ S → z = u := by
      intro z hz hzS
      by_contra hzu
      let w := p₁.takeUntil z hz
      have hw_sub : ∀ y ∈ w.support, y ∈ p₁.support := fun y hy =>
        Walk.support_takeUntil_subset_support p₁ hz hy
      have hu_not_w : u ∉ w.support := by
        intro huw
        have hEq := Walk.take_spec p₁ hz
        have hnd1 := hp1_path.support_nodup
        rw [← hEq, Walk.support_append, List.nodup_append] at hnd1
        have hu_end : u ∈ (p₁.dropUntil z hz).support.tail := by
          cases hd : p₁.dropUntil z hz with
          | nil => exact absurd rfl hzu
          | cons _ d' => exact d'.end_mem_support
        exact hnd1.2.2 u huw u hu_end rfl
      have hv_not_w : v ∉ w.support := by
        intro hvw
        have hv_p1 : v ∈ p₁.support := hw_sub v hvw
        have hnd := hnd_all
        rw [← hspec1, Walk.support_append, List.nodup_append] at hnd
        have hv_tail : v ∈ p_rest.support.tail := by
          cases hr : p_rest with
          | nil =>
            rw [hr, Walk.support_nil, List.mem_singleton] at horder
            exact absurd horder.symm huv
          | cons _ r' =>
            rw [hr, Walk.support_cons, List.mem_cons] at horder
            exact horder.resolve_left huv.symm
        exact hnd.2.2 v hv_p1 v hv_tail rfl
      rcases hfirst_in_S w hs' ⟨z, w.end_mem_support, hzS⟩ with huw | hvw
      · exact hu_not_w huw
      · exact hv_not_w hvw
    -- Claim 2: no vertex of `p₃` except `v` lies in `S`.
    have hp3_out : ∀ z ∈ p₃.support, z ∈ S → z = v := by
      intro z hz hzS
      by_contra hzv
      let w := (p₃.dropUntil z hz).reverse
      have hw_sub : ∀ y ∈ w.support, y ∈ p₃.support := fun y hy => by
        rw [Walk.support_reverse, List.mem_reverse] at hy
        exact Walk.support_dropUntil_subset_support p₃ hz hy
      have hv_not_w : v ∉ w.support := by
        intro hvw
        rw [Walk.support_reverse, List.mem_reverse] at hvw
        have hEq := Walk.take_spec p₃ hz
        have hnd3 := hp3_path.support_nodup
        rw [← hEq, Walk.support_append, List.nodup_append] at hnd3
        have hv_take : v ∈ (p₃.takeUntil z hz).support := Walk.start_mem_support _
        cases hd : p₃.dropUntil z hz with
        | nil =>
          rw [hd, Walk.support_nil, List.mem_singleton] at hvw
          exact hzv hvw.symm
        | cons _ d' =>
          rw [hd, Walk.support_cons, List.mem_cons] at hvw
          rcases hvw with hzv' | hvd'
          · exact hzv hzv'.symm
          · exact hnd3.2.2 v hv_take v (by simpa [hd] using hvd') rfl
      have hu_not_w : u ∉ w.support := by
        intro huw
        have hu_p3 : u ∈ p₃.support := hw_sub u huw
        have hnd_r := hpr_path.support_nodup
        rw [← hspec2, Walk.support_append, List.nodup_append] at hnd_r
        cases hp3e : p₃ with
        | nil =>
          rw [hp3e, Walk.support_nil, List.mem_singleton] at hu_p3
          exact absurd hu_p3 huv
        | cons _ p3' =>
          rw [hp3e, Walk.support_cons, List.mem_cons] at hu_p3
          rcases hu_p3 with rfl | hu3'
          · exact absurd rfl huv
          · exact hnd_r.2.2 u p₂.start_mem_support u (by simpa [hp3e] using hu3') rfl
      rcases hfirst_in_S w ht' ⟨z, by simp [w], hzS⟩ with huw | hvw
      · exact hu_not_w huw
      · exact hv_not_w hvw
    -- Claim 3: every `x ∈ S` appears in `p₂.support`!
    have hp2_cov : ∀ x ∈ S, x ∈ p₂.support := by
      intro x hxS
      have hx := hcov' x hxS
      rw [← hspec1, Walk.support_append, List.mem_append] at hx
      rcases hx with hx1 | hxr
      · have hxu := hp1_out x hx1 hxS
        subst hxu; exact p₂.start_mem_support
      · have hxr' : x ∈ p_rest.support := List.mem_of_mem_tail hxr
        rw [← hspec2, Walk.support_append, List.mem_append] at hxr'
        rcases hxr' with hx2 | hx3
        · exact hx2
        · have hxv := hp3_out x (List.mem_of_mem_tail hx3) hxS
          subst hxv; exact p₂.end_mem_support
    -- Claim 4: every vertex of `p₂` lies in `S` (using `x₀ ∈ S \ {u, v}`!).
    have hp2_in : ∀ z ∈ p₂.support, z ∈ S := by
      intro z hz
      by_contra hzNot
      have hzu : z ≠ u := fun h => hzNot (h ▸ huS)
      have hzv : z ≠ v := fun h => hzNot (h ▸ hvS)
      set qL := p₂.takeUntil z hz
      set qR := p₂.dropUntil z hz
      have hq_spec : qL.append qR = p₂ := Walk.take_spec p₂ hz
      have hqL_path : qL.IsPath := hp2_path.takeUntil hz
      have hqR_path : qR.IsPath := hp2_path.dropUntil hz
      have hx0_p2 : x₀ ∈ p₂.support := hp2_cov x₀ hx0S
      rw [← hq_spec, Walk.support_append, List.mem_append] at hx0_p2
      rcases hx0_p2 with hx0L | hx0R
      · let w := (qL.dropUntil x₀ hx0L).reverse
        have hw_sub_qL : ∀ y ∈ w.support, y ∈ qL.support := fun y hy => by
          rw [Walk.support_reverse, List.mem_reverse] at hy
          exact Walk.support_dropUntil_subset_support qL hx0L hy
        have hu_not_w : u ∉ w.support := by
          intro huw
          rw [Walk.support_reverse, List.mem_reverse] at huw
          have hndL := hqL_path.support_nodup
          have hEq := Walk.take_spec qL hx0L
          rw [← hEq, Walk.support_append, List.nodup_append] at hndL
          cases hd : qL.dropUntil x₀ hx0L with
          | nil =>
            rw [hd, Walk.support_nil, List.mem_singleton] at huw
            exact hx0u huw.symm
          | cons _ d' =>
            rw [hd, Walk.support_cons, List.mem_cons] at huw
            rcases huw with rfl | hud'
            · exact hx0u rfl
            · exact hndL.2.2 u (qL.takeUntil x₀ hx0L).start_mem_support u
                (by simpa [hd] using hud') rfl
        have hv_not_w : v ∉ w.support := by
          intro hvw
          have hvL : v ∈ qL.support := hw_sub_qL v hvw
          have hnd2 := hp2_path.support_nodup
          rw [← hq_spec, Walk.support_append, List.nodup_append] at hnd2
          have hv_tail : v ∈ qR.support.tail := by
            cases hr : qR with
            | nil => exact absurd rfl hzv
            | cons _ r' => exact r'.end_mem_support
          exact hnd2.2.2 v hvL v hv_tail rfl
        rcases hfirst_in_S w hzNot ⟨x₀, by simp [w], hx0S⟩ with huw | hvw
        · exact hu_not_w huw
        · exact hv_not_w hvw
      · have hx0R' : x₀ ∈ qR.support := List.mem_of_mem_tail hx0R
        let w := qR.takeUntil x₀ hx0R'
        have hw_sub_qR : ∀ y ∈ w.support, y ∈ qR.support := fun y hy =>
          Walk.support_takeUntil_subset_support qR hx0R' hy
        have hv_not_w : v ∉ w.support := by
          intro hvw
          have hndR := hqR_path.support_nodup
          have hEq := Walk.take_spec qR hx0R'
          rw [← hEq, Walk.support_append, List.nodup_append] at hndR
          have hv_end : v ∈ (qR.dropUntil x₀ hx0R').support.tail := by
            cases hd : qR.dropUntil x₀ hx0R' with
            | nil => exact absurd rfl hx0v
            | cons _ d' => exact d'.end_mem_support
          exact hndR.2.2 v hvw v hv_end rfl
        have hu_not_w : u ∉ w.support := by
          intro huw
          have huR : u ∈ qR.support := hw_sub_qR u huw
          have hnd2 := hp2_path.support_nodup
          rw [← hq_spec, Walk.support_append, List.nodup_append] at hnd2
          cases hr : qR with
          | nil =>
            rw [hr, Walk.support_nil, List.mem_singleton] at huR
            exact hzu huR.symm
          | cons _ r' =>
            rw [hr, Walk.support_cons, List.mem_cons] at huR
            rcases huR with rfl | hur'
            · exact hzu rfl
            · exact hnd2.2.2 u qL.start_mem_support u (by simpa [hr] using hur') rfl
        rcases hfirst_in_S w hzNot ⟨x₀, w.end_mem_support, hx0S⟩ with huw | hvw
        · exact hu_not_w huw
        · exact hv_not_w hvw
    -- Lift `p₂` to `G.induce S`!
    let q : (G.induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩ := liftWalkInduce p₂ huS hvS hp2_in
    have hq_sup : q.support.map Subtype.val = p₂.support := support_liftWalkInduce p₂ huS hvS hp2_in
    refine ⟨q, Walk.IsPath.mk' ?_, fun x => ?_⟩
    · exact List.Nodup.of_map Subtype.val (hq_sup ▸ hp2_path.support_nodup)
    · have hx : x.1 ∈ q.support.map Subtype.val := hq_sup ▸ hp2_cov x.1 x.2
      rcases List.mem_map.mp hx with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
  -- Either `v ∈ (p.dropUntil u ...).support`, or `u ∈ (p.reverse.dropUntil v ...).support`!
  by_cases hord : v ∈ (p.dropUntil u (hcov u huS)).support
  · exact hordered hs ht p hp hcov hord
  · have hcov_rev : ∀ x ∈ S, x ∈ p.reverse.support := fun x hx => by
      rw [Walk.support_reverse, List.mem_reverse]; exact hcov x hx
    have hord_rev : v ∈ (p.reverse.dropUntil u (hcov_rev u huS)).support := by
      have hv_take : v ∈ (p.takeUntil u (hcov u huS)).support := by
        have hv := hcov v hvS
        rw [← Walk.take_spec p (hcov u huS), Walk.support_append, List.mem_append] at hv
        exact hv.resolve_right fun h => hord (List.mem_of_mem_tail h)
      -- Since `p = (p.takeUntil u).append (p.dropUntil u)`, `p.reverse` reaches `u` before `v`!
      have hrev_eq : p.reverse = (p.dropUntil u (hcov u huS)).reverse.append
          (p.takeUntil u (hcov u huS)).reverse := by
        rw [← Walk.reverse_append, Walk.take_spec]
      -- If `v ∉ (p.reverse.dropUntil u).support`, then `v ∈ (p.reverse.takeUntil u).support`,
      -- which is contained in `(p.dropUntil u).reverse.support`, contradicting `hord`!
      by_contra hnot
      have hv_take_rev : v ∈ (p.reverse.takeUntil u (hcov_rev u huS)).support := by
        have hv := hcov_rev v hvS
        rw [← Walk.take_spec p.reverse (hcov_rev u huS), Walk.support_append, List.mem_append] at hv
        exact hv.resolve_right fun h => hnot (List.mem_of_mem_tail h)
      -- `p.reverse.takeUntil u` stops at the first occurrence of `u` in `p.reverse`,
      -- and `u` already occurs at the end of `(p.dropUntil u).reverse`, so it is a prefix.
      have hnd_rev := hp.reverse.support_nodup
      have hv_drop : v ∈ (p.dropUntil u (hcov u huS)).reverse.support := by
        have hv_in_take : v ∈ (p.takeUntil u (hcov u huS)).reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact hv_take
        -- Since `p.reverse` has `Nodup` support, `v` appears only once in `p.reverse.support`,
        -- inside `(p.takeUntil u).reverse.support.tail`, so strictly after `u`.
        exfalso
        have hspec_rev := Walk.take_spec p.reverse (hcov_rev u huS)
        -- Compare two decompositions of `p.reverse.support` at `u` (`Nodup`!):
        set L₁ := (p.reverse.takeUntil u (hcov_rev u huS)).support
        set L₂ := (p.dropUntil u (hcov u huS)).reverse.support
        set R₁ := (p.reverse.dropUntil u (hcov_rev u huS)).support.tail
        set R₂ := (p.takeUntil u (hcov u huS)).reverse.support.tail
        have hEq_sup : L₁ ++ R₁ = L₂ ++ R₂ := by
          rw [← Walk.support_append, hspec_rev, hrev_eq, Walk.support_append]
        have hdrop_prefix : L₁.length ≤ L₂.length := by
          have hnd_sum : (L₁ ++ R₁).Nodup := by
            rw [← Walk.support_append, hspec_rev]; exact hnd_rev
          have hu_end1 : L₁.getLast (Walk.support_ne_nil _) = u := Walk.getLast_support _
          have hu_end2 : L₂.getLast (Walk.support_ne_nil _) = u := Walk.getLast_support _
          by_contra hgt
          push Not at hgt
          have hL2_pos : 0 < L₂.length := List.length_pos_iff_ne_nil.mpr (Walk.support_ne_nil _)
          have hL1_pos : 0 < L₁.length := by omega
          have hi2 : L₂.length - 1 < L₂.length := by omega
          have hi1 : L₂.length - 1 < L₁.length := by omega
          have hget2 : (L₂ ++ R₂)[L₂.length - 1]'(by rw [List.length_append]; omega) = u := by
            rw [List.getElem_append_left hi2]
            rw [List.getLast_eq_getElem] at hu_end2
            exact hu_end2
          have hget1 : (L₁ ++ R₁)[L₂.length - 1]'(by rw [List.length_append]; omega) =
              L₁[L₂.length - 1]'hi1 :=
            List.getElem_append_left hi1
          have hget_eq : L₁[L₂.length - 1]'hi1 = u := by
            rw [← hget1]; simpa only [hEq_sup] using hget2
          have hget_last : L₁[L₁.length - 1]'(by omega) = u := by
            rw [List.getLast_eq_getElem] at hu_end1; exact hu_end1
          have hndL1 : L₁.Nodup := (List.nodup_append.mp hnd_sum).1
          have hinj := List.nodup_iff_injective_getElem.mp hndL1
          have := congrArg Fin.val (@hinj ⟨L₂.length - 1, hi1⟩ ⟨L₁.length - 1, by omega⟩
            (hget_eq.trans hget_last.symm))
          simp at this; omega
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_take_rev
        have hv_in_rhs : L₁[i] ∈ (p.dropUntil u (hcov u huS)).reverse.support := by
          have hi2 : i < L₂.length := by omega
          have hgetL : (L₁ ++ R₁)[i]'(by rw [List.length_append]; omega) = L₁[i] :=
            List.getElem_append_left hi
          have hgetR : (L₂ ++ R₂)[i]'(by rw [List.length_append]; omega) = L₂[i] :=
            List.getElem_append_left hi2
          rw [← hgetL]
          have hidx : (L₁ ++ R₁)[i]'(by rw [List.length_append]; omega) =
              (L₂ ++ R₂)[i]'(by rw [List.length_append]; omega) := by
            congr 1
          rw [hidx, hgetR]
          exact List.getElem_mem hi2
        rw [Walk.support_reverse, List.mem_reverse] at hv_in_rhs
        exact hord hv_in_rhs
      exact absurd (by rwa [Walk.support_reverse, List.mem_reverse] at hv_drop) hord
    exact hordered ht hs p.reverse hp.reverse hcov_rev hord_rev

/-! ### Main equivalence for the 13-vertex odd grid gadget reduction -/

/-- Exact yes/no correctness of `toGridSnake`: `toGridSnake L` is snake-winnable if and only if
`L` has a Hamiltonian cycle (`Theorem 3.7` / Appendix B reduction). -/
theorem toGridSnake_mem_GridSnake_iff (L : GridGraphInstance) :
    toGridSnake L ∈ GridSnake ↔ L ∈ GridHamCycle := by
  classical
  set V := dedupFirst L
  set opt := topRightVertex V
  set bcond := decide (4 ≤ V.length ∧ V.length % 2 = 0) && opt.isSome &&
    V.contains ((opt.getD (0, 0)).1 - 1, (opt.getD (0, 0)).2)
  by_cases hcond : bcond = true
  · -- Main case: `4 ≤ |V|`, `|V|` even, `opt = some v`, and `u = (v.1 - 1, v.2) ∈ V`.
    have hcond' := hcond
    simp only [bcond, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcond'
    rcases hcond' with ⟨⟨⟨hV4, hVeven⟩, hsome⟩, hu_in⟩
    obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp hsome
    have hv_get : opt.getD (0, 0) = v := by simp [hv_eq]
    rw [hv_get] at hu_in
    obtain ⟨hv_in, hv_max⟩ := topRightVertex_spec hv_eq
    set u : ℤ × ℤ := (v.1 - 1, v.2)
    set W : List (ℤ × ℤ) := snakeGadgetOffsets.map fun δ => (v.1 + δ.1, v.2 + δ.2)
    have hto_eq : toGridSnake L = V ++ W := by
      unfold toGridSnake
      change (if bcond = true then
          V ++ snakeGadgetOffsets.map fun δ =>
            ((opt.getD (0, 0)).1 + δ.1, (opt.getD (0, 0)).2 + δ.2)
        else noInstanceP3) = V ++ W
      simp [hcond, hv_get, W]
    -- `V ++ W` is duplicate-free because every `w ∈ W` has `w.2 ≥ v.2 + 1 > q.2` for all `q ∈ V`!
    have hW_y : ∀ w ∈ W, v.2 + 1 ≤ w.2 := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨δ, hδ, rfl⟩
      simp only [snakeGadgetOffsets, List.mem_cons, List.not_mem_nil, or_false] at hδ
      rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    have hdisj : ∀ p ∈ V, p ∉ W := by
      intro p hp hpW
      have h1 := hv_max p hp
      have h2 := hW_y p hpW
      omega
    have hW_nd : W.Nodup := by
      rw [List.nodup_map_iff_inj_on]
      · intro a _ b _ hab
        rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
        simp only [Prod.mk.injEq] at hab ⊢; omega
      · decide
    have hVW_nd : (V ++ W).Nodup :=
      List.nodup_append.mpr ⟨nodup_dedupFirst L, hW_nd, fun a ha b hb hEq => hdisj a ha (hEq ▸ hb)⟩
    have hverts' : (toGridSnake L).verts = V ++ W := by
      rw [hto_eq, GridGraphInstance.verts_of_nodup hVW_nd]
    have hlenW : W.length = 13 := by simp [W, snakeGadgetOffsets]
    have hlenVW : (toGridSnake L).verts.length = V.length + 13 := by
      rw [hverts', List.length_append, hlenW]
    -- Apply Corollary 3.6 (`snakeWinnable_iff_hasSpanningTheta_of_grid_odd`)!
    have hodd' : Odd (Fintype.card (Fin (toGridSnake L).verts.length)) := by
      rw [Fintype.card_fin, hlenVW]
      exact ⟨V.length / 2 + 6, by omega⟩
    have hcard' : 3 ≤ Fintype.card (Fin (toGridSnake L).verts.length) := by
      rw [Fintype.card_fin, hlenVW]; omega
    rw [show (toGridSnake L ∈ GridSnake) = SnakeWinnable (toGridSnake L).toSimpleGraph from rfl]
    rw [snakeWinnable_iff_hasSpanningTheta_of_grid_odd (isGridGraph_toSimpleGraph _) hodd' hcard']
    -- Work directly on the induced subgraph `G' := intGridGraph.induce {p | p ∈ V ++ W}`
    -- and `G := intGridGraph.induce {p | p ∈ V}` via `toSimpleGraphIso`!
    let S : Set (ℤ × ℤ) := {p | p ∈ V}
    let S' : Set (ℤ × ℤ) := {p | p ∈ V ++ W}
    have hS_eq : ({p | p ∈ L} : Set (ℤ × ℤ)) = S := by
      ext p; exact mem_dedupFirst.symm
    have hS'_eq : ({p | p ∈ toGridSnake L} : Set (ℤ × ℤ)) = S' := by
      ext p; simp [S', hto_eq]
    have eG : L.toSimpleGraph ≃g intGridGraph.induce S := by
      have := L.toSimpleGraphIso
      rwa [hS_eq] at this
    have eG' : (toGridSnake L).toSimpleGraph ≃g intGridGraph.induce S' := by
      have := (toGridSnake L).toSimpleGraphIso
      rwa [hS'_eq] at this
    let _ : Fintype S := Fintype.ofEquiv _ eG.toEquiv
    let _ : Fintype S' := Fintype.ofEquiv _ eG'.toEquiv
    rw [Iso.hasSpanningTheta_two_two_iff eG']
    have hcardS' : Fintype.card S' = V.length + 13 := by
      rw [← Fintype.card_congr eG'.toEquiv, Fintype.card_fin, hlenVW]
    rw [hasSpanningTheta_two_two_iff, hcardS']
    -- Name the 13 gadget vertices inside `S'`!
    let mkW (δ : ℤ × ℤ) (hδ : δ ∈ snakeGadgetOffsets) : S' :=
      ⟨(v.1 + δ.1, v.2 + δ.2), List.mem_append_right V (List.mem_map_of_mem hδ)⟩
    let w_u : S' := mkW (-1, 1) (by decide)
    let g1  : S' := mkW (-1, 2) (by decide)
    let g2  : S' := mkW (-1, 3) (by decide)
    let g3  : S' := mkW (0, 3)  (by decide)
    let g4  : S' := mkW (0, 4)  (by decide)
    let g5  : S' := mkW (1, 4)  (by decide)
    let g6  : S' := mkW (2, 4)  (by decide)
    let g7  : S' := mkW (2, 3)  (by decide)
    let v₃  : S' := mkW (2, 2)  (by decide)
    let v₂  : S' := mkW (2, 1)  (by decide)
    let v₄  : S' := mkW (1, 2)  (by decide)
    let v₁  : S' := mkW (1, 1)  (by decide)
    let w_v : S' := mkW (0, 1)  (by decide)
    -- Every neighbor of `v₂` or `v₄` in `S'` is `v₁` or `v₃`!
    have hv2_nbrs : ∀ z : S', (intGridGraph.induce S').Adj v₂ z → z = v₁ ∨ z = v₃ := by
      rintro ⟨⟨zx, zy⟩, hz⟩ hadj
      change ((v.1 + 2) - zx).natAbs + ((v.2 + 1) - zy).natAbs = 1 at hadj
      rcases List.mem_append.mp hz with hzV | hzW
      · have := hv_max (zx, zy) hzV; omega
      · rcases List.mem_map.mp hzW with ⟨δ, hδ, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        simp only [snakeGadgetOffsets, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (exfalso; omega)
        · right; apply Subtype.ext; dsimp [v₃, mkW]; exact Prod.ext (by omega) (by omega)
        · left; apply Subtype.ext; dsimp [v₁, mkW]; exact Prod.ext (by omega) (by omega)
    have hv4_nbrs : ∀ z : S', (intGridGraph.induce S').Adj v₄ z → z = v₁ ∨ z = v₃ := by
      rintro ⟨⟨zx, zy⟩, hz⟩ hadj
      change ((v.1 + 1) - zx).natAbs + ((v.2 + 2) - zy).natAbs = 1 at hadj
      rcases List.mem_append.mp hz with hzV | hzW
      · have := hv_max (zx, zy) hzV; omega
      · rcases List.mem_map.mp hzW with ⟨δ, hδ, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        simp only [snakeGadgetOffsets, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (exfalso; omega)
        · right; apply Subtype.ext; dsimp [v₃, mkW]; exact Prod.ext (by omega) (by omega)
        · left; apply Subtype.ext; dsimp [v₁, mkW]; exact Prod.ext (by omega) (by omega)
    constructor
    · -- BACKWARD: `Θ(|V'| - 3, 2, 2)` in `G'` → Hamiltonian cycle in `G`!
      rintro ⟨a, b, c₁, c₂, P, hab, hc12, hc1P, hc2P, hP_path, hPlen, hac1, hc1b, hac2, hc2b, hcov⟩
      have hv24_ne : v₂ ≠ v₄ := by
        intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, v₄, mkW] at this
      -- Cycles `C₁` (omitting `c₂`) and `C₂` (omitting `c₁`) both have length `≥ 16 > 4`.
      let C₁ : (intGridGraph.induce S').Walk a a :=
        P.append (Walk.cons hc1b.symm (Walk.cons hac1.symm Walk.nil))
      let C₂ : (intGridGraph.induce S').Walk a a :=
        P.append (Walk.cons hc2b.symm (Walk.cons hac2.symm Walk.nil))
      have mkCycle : ∀ (c₀ : S') (hc0P : c₀ ∉ P.support) (ha0 : (intGridGraph.induce S').Adj a c₀)
          (h0b : (intGridGraph.induce S').Adj c₀ b),
          (P.append (Walk.cons h0b.symm (Walk.cons ha0.symm Walk.nil))).IsCycle := by
        intro c₀ hc0P ha0 h0b
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · rw [Walk.edges_append]
          refine List.nodup_append.mpr ⟨hP_path.edges_nodup, ?_, ?_⟩
          · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton,
              Sym2.eq_iff, List.nodup_nil, and_true]
            refine ⟨?_, by simp⟩
            rintro (⟨h1, _⟩ | h2)
            · exact hc0P (h1 ▸ P.end_mem_support)
            · exact hab h2.symm
          · intro e heP e' he2 hEq
            subst hEq
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false] at he2
            rcases he2 with rfl | rfl
            · exact hc0P (Walk.snd_mem_support_of_mem_edges P heP)
            · exact hc0P (Walk.fst_mem_support_of_mem_edges P heP)
        · intro hnil; have := congrArg Walk.length hnil; simp at this
        · rw [Walk.support_append]
          have htail :
              (P.support ++ (Walk.cons h0b.symm (Walk.cons ha0.symm Walk.nil)).support.tail).tail =
              P.support.tail ++ [c₀, a] := by
            cases hP : P.support with
            | nil => exact absurd hP (Walk.support_ne_nil P)
            | cons x t => simp [Walk.support_cons]
          rw [htail]
          refine List.nodup_append.mpr ⟨hP_path.support_nodup.tail, ?_, ?_⟩
          · rw [List.nodup_cons]
            exact ⟨by rw [List.mem_singleton]; exact fun h => hc0P (h ▸ P.start_mem_support),
              List.nodup_singleton _⟩
          · intro x hx y hy hxy; subst hxy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with hxc | hxa
            · exact hc0P (hxc ▸ List.mem_of_mem_tail hx)
            · have hnd := hP_path.support_nodup
              cases hPs : P.support with
              | nil => exact absurd hPs (Walk.support_ne_nil P)
              | cons s t =>
                have hs : s = a := by simpa [hPs] using P.head_support
                subst hs
                rw [hPs, List.nodup_cons] at hnd
                rw [hPs, List.tail_cons, hxa] at hx
                exact hnd.1 hx
      have hC1_cyc : C₁.IsCycle := mkCycle c₁ hc1P hac1 hc1b
      have hC2_cyc : C₂.IsCycle := mkCycle c₂ hc2P hac2 hc2b
      have hC1_len : C₁.length = V.length + 12 := by
        simp only [C₁, Walk.length_append, Walk.length_cons, Walk.length_nil, hPlen]; omega
      have hC2_len : C₂.length = V.length + 12 := by
        simp only [C₂, Walk.length_append, Walk.length_cons, Walk.length_nil, hPlen]; omega
      have hc2_in : c₂ = v₂ ∨ c₂ = v₄ := by
        by_contra hnot; push Not at hnot
        have h2C1 : v₂ ∈ C₁.support := by
          rcases hcov v₂ with hP | rfl | hEq
          · rw [Walk.support_append]; exact List.mem_append_left _ hP
          · simp [C₁]
          · exact absurd hEq.symm hnot.1
        have h4C1 : v₄ ∈ C₁.support := by
          rcases hcov v₄ with hP | rfl | hEq
          · rw [Walk.support_append]; exact List.mem_append_left _ hP
          · simp [C₁]
          · exact absurd hEq.symm hnot.2
        have hle := isCycle_length_le_four_of_deg_two_pair hv24_ne hv2_nbrs hv4_nbrs
          hC1_cyc h2C1 h4C1
        omega
      have hc1_in : c₁ = v₂ ∨ c₁ = v₄ := by
        by_contra hnot; push Not at hnot
        have h2C2 : v₂ ∈ C₂.support := by
          rcases hcov v₂ with hP | hEq | rfl
          · rw [Walk.support_append]; exact List.mem_append_left _ hP
          · exact absurd hEq.symm hnot.1
          · simp [C₂]
        have h4C2 : v₄ ∈ C₂.support := by
          rcases hcov v₄ with hP | hEq | rfl
          · rw [Walk.support_append]; exact List.mem_append_left _ hP
          · exact absurd hEq.symm hnot.2
          · simp [C₂]
        have hle := isCycle_length_le_four_of_deg_two_pair hv24_ne hv2_nbrs hv4_nbrs
          hC2_cyc h2C2 h4C2
        omega
      -- Therefore `{c₁, c₂} = {v₂, v₄}` and `{a, b} = {v₁, v₃}`!
      have ha_in : a = v₁ ∨ a = v₃ := by
        rcases hc1_in with rfl | rfl
        · exact hv2_nbrs a hac1.symm
        · exact hv4_nbrs a hac1.symm
      have hb_in : b = v₁ ∨ b = v₃ := by
        rcases hc1_in with rfl | rfl
        · exact hv2_nbrs b hc1b
        · exact hv4_nbrs b hc1b
      -- Define `SV : Set S'` = the vertices coming from `V`!
      let SV : Set S' := {x | x.1 ∈ V}
      have ha_not : a ∉ SV := by
        rcases ha_in with rfl | rfl <;> exact fun h => hdisj _ h (List.mem_map_of_mem (by decide))
      have hb_not : b ∉ SV := by
        rcases hb_in with rfl | rfl <;> exact fun h => hdisj _ h (List.mem_map_of_mem (by decide))
      have hu' : (⟨u, List.mem_append_left W hu_in⟩ : S') ∈ SV := hu_in
      have hv' : (⟨v, List.mem_append_left W hv_in⟩ : S') ∈ SV := hv_in
      have huv' : (⟨u, List.mem_append_left W hu_in⟩ : S') ≠ ⟨v, List.mem_append_left W hv_in⟩ := by
        intro h; have := congrArg (fun x : S' => x.1.1) h; simp [u] at this
      -- Since `4 ≤ V.length`, there exists `x₀ ∈ V \ {u, v}`!
      have hx0_ex : ∃ x₀ ∈ V, x₀ ≠ u ∧ x₀ ≠ v := by
        have hflt : (V.filter fun p => decide (p ≠ u ∧ p ≠ v)).length ≥ 2 := by
          have hsub : V.toFinset \ ({u, v} : Finset (ℤ × ℤ)) ⊆
              (V.filter fun p => decide (p ≠ u ∧ p ≠ v)).toFinset := by
            intro p hp
            simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert,
              Finset.mem_singleton, not_or, List.mem_filter, decide_eq_true_eq] at hp ⊢
            exact hp
          have hle := Finset.card_le_card hsub
          have hVcard : V.toFinset.card = V.length :=
            List.toFinset_card_of_nodup (nodup_dedupFirst L)
          have h1 : (V.toFinset \ ({u, v} : Finset (ℤ × ℤ))).card ≥ V.length - 2 := by
            have := Finset.le_card_sdiff ({u, v} : Finset (ℤ × ℤ)) V.toFinset
            rw [hVcard] at this
            have h2 : ({u, v} : Finset (ℤ × ℤ)).card ≤ 2 := Finset.card_le_two
            omega
          have h3 : (V.filter fun p => decide (p ≠ u ∧ p ≠ v)).toFinset.card ≤
              (V.filter fun p => decide (p ≠ u ∧ p ≠ v)).length := List.toFinset_card_le _
          omega
        have hne : V.filter (fun p => decide (p ≠ u ∧ p ≠ v)) ≠ [] := by
          intro h; rw [h] at hflt; simp at hflt
        obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ hne
        simp only [List.mem_filter, decide_eq_true_eq] at hx₀
        exact ⟨x₀, hx₀.1, hx₀.2.1, hx₀.2.2⟩
      obtain ⟨x₀, hx0_in, hx0_ne_u, hx0_ne_v⟩ := hx0_ex
      -- Only `u` and `v` in `SV` have any neighbor outside `SV` (in `W`)!
      have hcut : ∀ x ∈ SV, ∀ y : S', y ∉ SV → (intGridGraph.induce S').Adj x y →
          x = ⟨u, List.mem_append_left W hu_in⟩ ∨ x = ⟨v, List.mem_append_left W hv_in⟩ := by
        intro x hx y hy hadj
        have hyW : y.1 ∈ W := (List.mem_append.mp y.2).resolve_left hy
        rcases List.mem_map.mp hyW with ⟨δ, hδ, hyEq⟩
        have hxmax := hv_max x.1 hx
        change (x.1.1 - y.1.1).natAbs + (x.1.2 - y.1.2).natAbs = 1 at hadj
        rw [← hyEq] at hadj
        simp only [snakeGadgetOffsets, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (exfalso; omega)
        · left; apply Subtype.ext; dsimp [u]; exact Prod.ext (by omega) (by omega)
        · right; apply Subtype.ext; dsimp only; exact Prod.ext (by omega) (by omega)
      -- Every `x ∈ SV` is in `P.support` (since `c₁, c₂ ∈ {v₂, v₄} ⊆ W` are disjoint from `SV`!)
      have hcov_SV : ∀ x ∈ SV, x ∈ P.support := by
        intro x hx
        rcases hcov x with hP | rfl | rfl
        · exact hP
        · exfalso
          rcases hc1_in with rfl | rfl <;>
            exact hdisj _ hx (List.mem_map_of_mem (by decide))
        · exfalso
          rcases hc2_in with rfl | rfl <;>
            exact hdisj _ hx (List.mem_map_of_mem (by decide))
      obtain ⟨q, hq_path, hq_cov⟩ := exists_induced_hamPath_of_two_entry_cut hu' hv'
        (show (⟨x₀, List.mem_append_left W hx0_in⟩ : S') ∈ SV from hx0_in)
        huv' (fun h => hx0_ne_u (congrArg Subtype.val h))
        (fun h => hx0_ne_v (congrArg Subtype.val h)) hcut ha_not hb_not hP_path hcov_SV
      -- Map `q` along `((intGridGraph.induce S').induce SV) ≃g L.toSimpleGraph` and close it.
      let eSV : (intGridGraph.induce S').induce SV ≃g L.toSimpleGraph :=
        { toFun := fun x => eG.symm ⟨x.1.1, x.2⟩
          invFun := fun i => ⟨⟨(eG i).1, List.mem_append_left W (eG i).2⟩, (eG i).2⟩
          left_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext; dsimp only
            exact congrArg (fun p : S => p.1) (eG.apply_symm_apply ⟨x.1.1, x.2⟩)
          right_inv := fun i => by simp
          map_rel_iff' := fun {x y} => by
            simpa using eG.symm.map_rel_iff (a := ⟨x.1.1, x.2⟩) (b := ⟨y.1.1, y.2⟩) }
      let qL : L.toSimpleGraph.Walk (eSV ⟨⟨u, _⟩, hu'⟩) (eSV ⟨⟨v, _⟩, hv'⟩) := q.map eSV.toHom
      have hqL_path : qL.IsPath := hq_path.map eSV.injective
      have hqL_cov : ∀ i : Fin L.verts.length, i ∈ qL.support := fun i => by
        rw [Walk.support_map, List.mem_map]
        exact ⟨eSV.symm i, hq_cov (eSV.symm i), eSV.apply_symm_apply i⟩
      have hvu_adj : L.toSimpleGraph.Adj (eSV ⟨⟨v, _⟩, hv'⟩) (eSV ⟨⟨u, _⟩, hu'⟩) := by
        rw [eSV.map_rel_iff]
        change (v.1 - (v.1 - 1)).natAbs + (v.2 - v.2).natAbs = 1
        omega
      let cyc : L.toSimpleGraph.Walk (eSV ⟨⟨v, _⟩, hv'⟩) (eSV ⟨⟨v, _⟩, hv'⟩) :=
        Walk.cons hvu_adj qL
      have hqL_len : 3 ≤ qL.length := by
        have hsup := qL.length_support
        have hcard_le : Fintype.card (Fin L.verts.length) ≤ qL.support.length := by
          have : Finset.univ ⊆ qL.support.toFinset := fun i _ => List.mem_toFinset.mpr (hqL_cov i)
          have := Finset.card_le_card this
          rw [Finset.card_univ, List.toFinset_card_of_nodup hqL_path.support_nodup] at this
          exact this
        rw [Fintype.card_fin] at hcard_le
        change V.length ≤ qL.support.length at hcard_le
        omega
      refine ⟨eSV ⟨⟨v, _⟩, hv'⟩, cyc, ?_⟩
      refine ⟨⟨⟨⟨?_⟩, by simp [cyc]⟩, by simpa [cyc] using hqL_path.support_nodup⟩, fun i => ?_⟩
      · simp only [cyc, Walk.edges_cons, List.nodup_cons]
        refine ⟨?_, hqL_path.edges_nodup⟩
        have hnot_edge : ∀ {x y : Fin L.verts.length} (w : L.toSimpleGraph.Walk x y),
            w.IsPath → 2 ≤ w.length → s(y, x) ∉ w.edges := by
          intro x y w hw hlen hmem
          cases w with
          | nil => simp at hlen
          | @cons _ z _ hxz w' =>
            rw [Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with hEq | hmem'
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, hxz'⟩ | ⟨hyz, _⟩
              · exact L.toSimpleGraph.loopless.irrefl _ (hxz' ▸ hxz)
              · subst hyz
                cases w' with
                | nil => simp at hlen
                | cons _ w'' =>
                  have hnd := hw.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.2.1 w''.end_mem_support
            · have hnd := hw.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (Walk.snd_mem_support_of_mem_edges w' hmem')
        exact hnot_edge qL hqL_path (by omega)
      · have hsup_tail : cyc.tail.support = qL.support := by simp [cyc]
        rw [hsup_tail]
        exact List.count_eq_one_of_mem hqL_path.support_nodup (hqL_cov i)
    · -- FORWARD: Hamiltonian cycle in `G` → `Θ(|V'| - 3, 2, 2)` in `G'`!
      rintro ⟨v₀, c, hc⟩
      let cG : (intGridGraph.induce S).Walk (eG v₀) (eG v₀) := c.map eG.toHom
      have hcG : cG.IsHamiltonianCycle := hc.map eG.bijective
      have hdeg_v : ∀ x : S, (intGridGraph.induce S).Adj ⟨v, hv_in⟩ x →
          x = ⟨u, hu_in⟩ ∨ ∀ y : S, (intGridGraph.induce S).Adj ⟨v, hv_in⟩ y →
            y = ⟨u, hu_in⟩ ∨ y = x := by
        intro x hx
        rcases topRight_adj_cases hv_max x.2 hx with h1 | h2
        · exact Or.inl (Subtype.ext h1)
        · right; intro y hy
          rcases topRight_adj_cases hv_max y.2 hy with hy1 | hy2
          · exact Or.inl (Subtype.ext hy1)
          · exact Or.inr (Subtype.ext (hy2.trans h2.symm))
      obtain ⟨pG, hpG_path, hpG_cov⟩ := exists_hamPath_of_hamCycle_deg_two hdeg_v hcG
      -- Embed `pG` into `intGridGraph.induce S'`!
      let emb : intGridGraph.induce S →g intGridGraph.induce S' :=
        { toFun := fun x => ⟨x.1, List.mem_append_left W x.2⟩
          map_rel' := fun h => h }
      have hemb_inj : Function.Injective emb :=
        fun _ _ h => Subtype.ext (congrArg (fun x : S' => x.1) h)
      let pV : (intGridGraph.induce S').Walk ⟨v, List.mem_append_left W hv_in⟩
          ⟨u, List.mem_append_left W hu_in⟩ := pG.map emb
      have hpV_path : pV.IsPath := hpG_path.map hemb_inj
      have hpV_in_V : ∀ x ∈ pV.support, x.1 ∈ V := by
        intro x hx
        rw [Walk.support_map, List.mem_map] at hx
        rcases hx with ⟨y, _, rfl⟩
        exact y.2
      -- Build the gadget tail walk `pTail : Walk u v₃` (`u - w_u - g1 - ... - g7 - v₃`)!
      let stepAdj : ∀ {x y : S'}, (x.1.1 - y.1.1).natAbs + (x.1.2 - y.1.2).natAbs = 1 →
          (intGridGraph.induce S').Adj x y := fun h => h
      let pTail : (intGridGraph.induce S').Walk ⟨u, List.mem_append_left W hu_in⟩ v₃ :=
        Walk.cons (v := w_u) (stepAdj (by dsimp [u, w_u, mkW]; omega))
        (Walk.cons (v := g1) (stepAdj (by dsimp [w_u, g1, mkW]; omega))
        (Walk.cons (v := g2) (stepAdj (by dsimp [g1, g2, mkW]; omega))
        (Walk.cons (v := g3) (stepAdj (by dsimp [g2, g3, mkW]; omega))
        (Walk.cons (v := g4) (stepAdj (by dsimp [g3, g4, mkW]; omega))
        (Walk.cons (v := g5) (stepAdj (by dsimp [g4, g5, mkW]; omega))
        (Walk.cons (v := g6) (stepAdj (by dsimp [g5, g6, mkW]; omega))
        (Walk.cons (v := g7) (stepAdj (by dsimp [g6, g7, mkW]; omega))
        (Walk.cons (v := v₃) (stepAdj (by dsimp [g7, v₃, mkW]; omega)) Walk.nil))))))))
      let pHead : (intGridGraph.induce S').Walk v₁ ⟨v, List.mem_append_left W hv_in⟩ :=
        Walk.cons (v := w_v) (stepAdj (by dsimp [v₁, w_v, mkW]; omega))
        (Walk.cons (v := ⟨v, List.mem_append_left W hv_in⟩)
          (stepAdj (by dsimp [w_v, mkW]; omega)) Walk.nil)
      let P : (intGridGraph.induce S').Walk v₁ v₃ := pHead.append (pV.append pTail)
      have hP_sup : P.support =
          v₁ :: w_v :: (pV.support ++ [w_u, g1, g2, g3, g4, g5, g6, g7, v₃]) := by
        simp [P, pHead, pTail, Walk.support_append, Walk.support_cons, Walk.support_nil]
      have htail_nd : ([v₁, w_v, w_u, g1, g2, g3, g4, g5, g6, g7, v₃] : List S').Nodup := by
        have hinj : Function.Injective (fun δ : ℤ × ℤ => (v.1 + δ.1, v.2 + δ.2)) := by
          intro a b h; rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
          simp only [Prod.mk.injEq] at h ⊢; omega
        have hmap_nd :
            (([v₁, w_v, w_u, g1, g2, g3, g4, g5, g6, g7, v₃] : List S').map Subtype.val).Nodup := by
          have : ([v₁, w_v, w_u, g1, g2, g3, g4, g5, g6, g7, v₃] : List S').map Subtype.val =
              ([(1, 1), (0, 1), (-1, 1), (-1, 2), (-1, 3), (0, 3), (0, 4), (1, 4), (2, 4),
                (2, 3), (2, 2)] : List (ℤ × ℤ)).map (fun δ => (v.1 + δ.1, v.2 + δ.2)) := rfl
          rw [this]
          exact (by decide : ([(1, 1), (0, 1), (-1, 1), (-1, 2), (-1, 3), (0, 3), (0, 4),
            (1, 4), (2, 4), (2, 3), (2, 2)] : List (ℤ × ℤ)).Nodup).map hinj
        exact List.Nodup.of_map Subtype.val hmap_nd
      have hP_nd : P.support.Nodup := by
        rw [hP_sup]
        have hnotV : ∀ x ∈ ([v₁, w_v, w_u, g1, g2, g3, g4, g5, g6, g7, v₃] : List S'), x.1 ∉ V := by
          intro x hx hxV
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hdisj _ hxV (List.mem_map_of_mem (by decide))
        have hnd1 : (pV.support ++ [w_u, g1, g2, g3, g4, g5, g6, g7, v₃]).Nodup := by
          refine List.nodup_append.mpr ⟨hpV_path.support_nodup, htail_nd.tail.tail, ?_⟩
          intro x hx y hy hEq; subst hEq
          exact hnotV x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) (hpV_in_V x hx)
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hnd1⟩
        · rw [List.mem_cons, List.mem_append, not_or, not_or]
          refine ⟨?_, fun h => hnotV v₁ (by simp) (hpV_in_V v₁ h), ?_⟩
          · intro hEq; have := (List.nodup_cons.mp htail_nd).1; exact this (hEq ▸ by simp)
          · intro h; exact (List.nodup_cons.mp htail_nd).1 (List.mem_cons_of_mem _ h)
        · rw [List.mem_append, not_or]
          refine ⟨fun h => hnotV w_v (by simp) (hpV_in_V w_v h), ?_⟩
          intro h; exact (List.nodup_cons.mp htail_nd.tail).1 h
      have hP_path : P.IsPath := Walk.IsPath.mk' hP_nd
      have hP_len : P.length = V.length + 13 - 3 := by
        have hpG_len : pG.support.length = V.length := by
          have hset : pG.support.toFinset = Finset.univ := by
            ext x; simp [hpG_cov x]
          have := congrArg Finset.card hset
          rw [List.toFinset_card_of_nodup hpG_path.support_nodup, Finset.card_univ,
            ← Fintype.card_congr eG.toEquiv, Fintype.card_fin] at this
          exact this
        have hpV_len : pV.length = V.length - 1 := by
          have h1 := pV.length_support
          have h2 : pV.support.length = V.length := by simp [pV, hpG_len]
          omega
        simp [P, pHead, pTail, Walk.length_append, hpV_len]; omega
      have hv13 : v₁ ≠ v₃ := by
        intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₁, v₃, mkW] at this
      have hv24 : v₂ ≠ v₄ := by
        intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, v₄, mkW] at this
      have hv2_notP : v₂ ∉ P.support := by
        rw [hP_sup]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, v₁, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, w_v, mkW] at this
        · intro h; exact hdisj _ (hpV_in_V v₂ h) (List.mem_map_of_mem (by decide))
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, w_u, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, g1, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, g2, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, g3, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, g4, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₂, g5, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.2) h; simp [v₂, g6, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.2) h; simp [v₂, g7, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.2) h; simp [v₂, v₃, mkW] at this
      have hv4_notP : v₄ ∉ P.support := by
        rw [hP_sup]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := congrArg (fun x : S' => x.1.2) h; simp [v₄, v₁, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, w_v, mkW] at this
        · intro h; exact hdisj _ (hpV_in_V v₄ h) (List.mem_map_of_mem (by decide))
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, w_u, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, g1, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, g2, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, g3, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, g4, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.2) h; simp [v₄, g5, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, g6, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, g7, mkW] at this
        · intro h; have := congrArg (fun x : S' => x.1.1) h; simp [v₄, v₃, mkW] at this
      refine ⟨v₁, v₃, v₂, v₄, P, hv13, hv24, hv2_notP, hv4_notP, hP_path, hP_len,
        by change ((v.1 + 1) - (v.1 + 2)).natAbs + ((v.2 + 1) - (v.2 + 1)).natAbs = 1; omega,
        by change ((v.1 + 2) - (v.1 + 2)).natAbs + ((v.2 + 1) - (v.2 + 2)).natAbs = 1; omega,
        by change ((v.1 + 1) - (v.1 + 1)).natAbs + ((v.2 + 1) - (v.2 + 2)).natAbs = 1; omega,
        by change ((v.1 + 1) - (v.1 + 2)).natAbs + ((v.2 + 2) - (v.2 + 2)).natAbs = 1; omega, ?_⟩
      intro w
      rcases List.mem_append.mp w.2 with hwV | hwW
      · left; rw [hP_sup]
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
        rw [Walk.support_map, List.mem_map]
        exact ⟨⟨w.1, hwV⟩, hpG_cov ⟨w.1, hwV⟩, Subtype.ext rfl⟩
      · rcases List.mem_map.mp hwW with ⟨δ, hδ, hwEq⟩
        simp only [snakeGadgetOffsets, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; rw [hP_sup]; have : w = w_u := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g1 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g2 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g3 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g4 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g5 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g6 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = g7 := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = v₃ := Subtype.ext hwEq.symm; subst this; simp
        · right; left; exact Subtype.ext hwEq.symm
        · right; right; exact Subtype.ext hwEq.symm
        · left; rw [hP_sup]; have : w = v₁ := Subtype.ext hwEq.symm; subst this; simp
        · left; rw [hP_sup]; have : w = w_v := Subtype.ext hwEq.symm; subst this; simp
  · -- Rejection case: `toGridSnake L = noInstanceP3 ∉ GridSnake`, and `L ∉ GridHamCycle`!
    have hto_eq : toGridSnake L = noInstanceP3 := by
      unfold toGridSnake
      change (if bcond = true then _ else noInstanceP3) = _
      simp [hcond]
    rw [hto_eq]
    refine ⟨fun h => absurd h noInstanceP3_not_mem_GridSnake, fun hHam => ?_⟩
    exfalso
    obtain ⟨heven, h4⟩ := even_card_and_four_le_of_mem_GridHamCycle hHam
    have hV4 : 4 ≤ V.length := h4
    have hmod : V.length % 2 = 0 := by
      rcases heven with ⟨k, hk⟩
      change V.length = k + k at hk
      omega
    have hVne : V ≠ [] := by intro h; rw [h] at hV4; simp at hV4
    have hsome : opt.isSome = true := topRightVertex_isSome_of_ne_nil hVne
    obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp hsome
    have hv_get : opt.getD (0, 0) = v := by simp [hv_eq]
    obtain ⟨hv_in, hv_max⟩ := topRightVertex_spec hv_eq
    have hu_not : (v.1 - 1, v.2) ∉ V := by
      intro hu_in
      apply hcond
      simp only [bcond, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, hv_get]
      exact ⟨⟨⟨hV4, hmod⟩, hsome⟩, hu_in⟩
    -- Since `(v.1 - 1, v.2) ∉ V`, vertex `v` has at most 1 neighbor in `L.toSimpleGraph`,
    -- contradicting `L ∈ GridHamCycle`!
    rcases hHam with ⟨v₀, c, hc⟩
    have hv_idx : V.idxOf v < L.verts.length := List.idxOf_lt_length_iff.mpr hv_in
    let iv : Fin L.verts.length := ⟨V.idxOf v, hv_idx⟩
    have hiv_val : L.verts[iv] = v := by simp [iv, V, GridGraphInstance.verts_eq_dedupFirst]
    have hmem_c : iv ∈ c.support := hc.mem_support iv
    obtain ⟨a, b, hab, hva, hvb⟩ := exists_two_adj_of_isCycle (hc.toIsCycle.rotate hmem_c)
    have ha_case := topRight_adj_cases hv_max (List.getElem_mem a.2) (hiv_val ▸ hva)
    have hb_case := topRight_adj_cases hv_max (List.getElem_mem b.2) (hiv_val ▸ hvb)
    have ha_eq : L.verts[a] = (v.1, v.2 - 1) :=
      ha_case.resolve_left (fun h => hu_not (h ▸ List.getElem_mem a.2))
    have hb_eq : L.verts[b] = (v.1, v.2 - 1) :=
      hb_case.resolve_left (fun h => hu_not (h ▸ List.getElem_mem b.2))
    exact hab ((List.nodup_iff_injective_getElem.mp (nodup_dedupFirst L)) (ha_eq.trans hb_eq.symm))

/-- Polynomial-time many-one reduction from `GridHamCycle` to `GridSnake` (`Theorem 3.7`). -/
theorem polyTimeReducible_GridHamCycle_GridSnake :
    PolyTimeReducible encGridGraphInstance encGridGraphInstance GridHamCycle GridSnake :=
  ⟨toGridSnake, computableInPolyTime_toGridSnake, fun L => (toGridSnake_mem_GridSnake_iff L).symm⟩

end Papers.arxiv_2506_21281
