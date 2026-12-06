module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harmender Gahlawat, "Pushing Cops and
   Robber on Graphs of Maximum Degree 4", arXiv:2505.21450v2, https://arxiv.org/abs/2505.21450v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.PursuitGame
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The Push Operation and Pushing Cops and Robber Game on Oriented Graphs

This module formalizes the vertex-pushing operation on directed and oriented graphs together with
the strong-push, weak-push, and classical Cops and Robber pursuit games studied in Harmender
Gahlawat, *Pushing Cops and Robber on Graphs of Maximum Degree 4* (`arXiv:2505.21450v2`), proved in
standard Lean axioms on top of `PaperLib.Combinatorics.Digraph`:

1. **Closed out-neighborhoods and vertex predicates**:
   `closedOutNeighborhood` ($N^+[v] = N^+(v) \cup \{v\}$), `IsDominating` ($N^+[v] = V$),
   `IsSourceIn` ($S \subseteq N^+[v]$), and `IsTrapped` ($N^+(v) = \emptyset$), bridged to
   `Digraph.IsSink` and `Digraph.outDegree`.
2. **Vertex push, list push, set push, and push-degree calculus**:
   `pushVertex` reversing all arcs incident to a single vertex $v$, involution and commutativity
   laws, preservation of looplessness, asymmetry (`Digraph.IsOriented`), underlying simple graphs,
   and `Digraph.IsOrientationOf`, compatibility with induced subdigraphs (`Digraph.induce`),
   complete out- and in-neighborhood and out- and in-degree transformation formulas for
   self-pushes, adjacent pushes, and non-adjacent pushes, iterated `pushList`, subset push
   `pushSet` with finite-list realization (`exists_pushList_eq_pushSet`), and `IsPushReachable`.
3. **Pushing Cops and Robber games and cop numbers**:
   per-cop action type `CopAction` (`move` and `push`), multi-cop capture predicates
   `StrongPushCapturesFrom`, `WeakPushCapturesFrom`, and `ClassicalCapturesFrom` (bridged to
   `Digraph.CopCapturesFrom 1` via `classicalCapturesFrom_iff_copCapturesFrom`), winning predicates
   and cop numbers (`strongPushCopNumber`, `weakPushCopNumber`, `copNumber`) with full inequality
   hierarchy $\mathsf{c_{sp}}(\overrightarrow{G}) \le \mathsf{c_{wp}}(\overrightarrow{G}) \le
   c(\overrightarrow{G})$, ergonomic single-cop inductives `OneCopStrongCaptures` and
   `OneCopWeakCaptures`, push-invariance of strong-push winning
   (`IsPushReachable.isStrongPushCopWin_iff`, `IsPushReachable.strongPushCopNumber_eq`), and
   disconnectedness sharpness (`not_isStrongPushCopWin_one_of_not_preconnected`).
4. **Capturing trapped and low-out-degree robbers and forced-move combinators**:
   capture of a trapped robber on any connected underlying graph under weak or strong push via
   shortest-path induction (`oneCopWeakCaptures_of_isTrapped`, `oneCopStrongCaptures_of_isTrapped`),
   out-neighborhood cardinality characterizations (`exists_eq_singleton_of_outDegree_eq_one`,
   `exists_eq_pair_of_outDegree_eq_two`), one-round trapping and capture from out-degree at most $1$
   (`oneCopStrongCaptures_of_outDegree_le_one`), and forced-move combinators
   (`oneCopStrongCaptures_of_push_outNeighbor_pair`,
   `oneCopStrongCaptures_of_push_self_inNeighbor_singleton`).

## Main declarations

- `Papers.«arxiv-2505.21450».closedOutNeighborhood`, `Papers.«arxiv-2505.21450».IsDominating`,
  `Papers.«arxiv-2505.21450».IsSourceIn`, `Papers.«arxiv-2505.21450».IsTrapped`
- `Papers.«arxiv-2505.21450».pushVertex`, `Papers.«arxiv-2505.21450».pushList`,
  `Papers.«arxiv-2505.21450».pushSet`, `Papers.«arxiv-2505.21450».IsPushReachable`,
  `Papers.«arxiv-2505.21450».exists_pushList_eq_pushSet`
- `Papers.«arxiv-2505.21450».CopAction`, `Papers.«arxiv-2505.21450».StrongPushCapturesFrom`,
  `Papers.«arxiv-2505.21450».WeakPushCapturesFrom`,
  `Papers.«arxiv-2505.21450».ClassicalCapturesFrom`,
  `Papers.«arxiv-2505.21450».classicalCapturesFrom_iff_copCapturesFrom`
- `Papers.«arxiv-2505.21450».IsStrongPushCopWin`, `Papers.«arxiv-2505.21450».IsWeakPushCopWin`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber`, `Papers.«arxiv-2505.21450».weakPushCopNumber`,
  `Papers.«arxiv-2505.21450».copNumber`, `Papers.«arxiv-2505.21450».OneCopStrongCaptures`,
  `Papers.«arxiv-2505.21450».OneCopWeakCaptures`
- `Papers.«arxiv-2505.21450».oneCopWeakCaptures_of_isTrapped`,
  `Papers.«arxiv-2505.21450».exists_strongLegal_isTrapped_of_outDegree_le_one`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_outDegree_le_one`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_push_outNeighbor_pair`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_push_self_inNeighbor_singleton`

## Source correspondence

- `main.tex`:
  - Section 1 (Introduction, lines 178–215): game rules for classical, weak-push, and strong-push
    Cops and Robber (`CopAction`, `StrongPushCapturesFrom`, `WeakPushCapturesFrom`,
    `ClassicalCapturesFrom`, `classicalCapturesFrom_iff_copCapturesFrom`), closed neighborhoods and
    dominating vertices (`closedOutNeighborhood`, `IsDominating`), cop numbers and the inequality
    $\mathsf{c_{sp}}(\overrightarrow{G}) \le \mathsf{c_{wp}}(\overrightarrow{G}) \le
    c(\overrightarrow{G})$ (`strongPushCopNumber_le_weakPushCopNumber`,
    `weakPushCopNumber_le_copNumber`), and failure of 1-cop strong-push winning on disconnected
    underlying graphs (`not_isStrongPushCopWin_one_of_not_preconnected`,
    `one_lt_strongPushCopNumber_of_not_preconnected`).
  - Section 2 (Preliminaries, lines 305–318): orientations, vertex push and underlying-graph
    invariance (`pushVertex`, `pushList`, `pushSet`, `IsPushReachable`,
    `isOrientationOf_pushVertex_iff`), sources in vertex subsets (`IsSourceIn`), and trapped robber
    positions (`IsTrapped`, `isTrapped_iff_isSink`, `isTrapped_iff_outDegree_eq_zero`).
  - Proposition 2.1 (lines 314–316): `oneCopWeakCaptures_of_isTrapped` and
    `oneCopStrongCaptures_of_isTrapped`.
  - Lemma 4.1 (lines 354–359):
    `exists_strongLegal_isTrapped_of_outDegree_le_one` and
    `oneCopStrongCaptures_of_outDegree_le_one`.
  - Remark 4.2 (lines 362–364):
    `oneCopStrongCaptures_robberStep_of_outNeighborSet_eq_singleton`,
    `oneCopStrongCaptures_of_push_outNeighbor_pair`, and
    `oneCopStrongCaptures_of_push_self_inNeighbor_singleton`.
-/

public section

namespace Papers.arxiv_2505_21450

/-! ### 1. Closed Out-Neighborhoods and Vertex Predicates -/

section NeighborhoodsAndPredicates
variable {V : Type*} {D : Digraph V}

/-- The closed out-neighborhood $N^+[v] = N^+(v) \cup \{v\}$ of a vertex `v` in a digraph `D`. -/
@[expose, nolint defsWithUnderscore] def closedOutNeighborhood (D : Digraph V) (v : V) : Set V :=
  insert v (D.outNeighborSet v)
lemma closedOutNeighborhood_def (D : Digraph V) (v : V) :
    closedOutNeighborhood D v = insert v (D.outNeighborSet v) := rfl
@[simp, grind =] theorem mem_closedOutNeighborhood_iff {v w : V} :
    w ∈ closedOutNeighborhood D v ↔ w = v ∨ D.Adj v w := .rfl
theorem self_mem_closedOutNeighborhood (D : Digraph V) (v : V) :
    v ∈ closedOutNeighborhood D v := .inl rfl
theorem mem_closedOutNeighborhood_of_adj {v w : V} (h : D.Adj v w) :
    w ∈ closedOutNeighborhood D v := .inr h

/-- A vertex `v` is dominating in `D` if its closed out-neighborhood covers `Set.univ`. -/
@[expose, nolint defsWithUnderscore] def IsDominating (D : Digraph V) (v : V) : Prop :=
  closedOutNeighborhood D v = Set.univ
lemma isDominating_def (D : Digraph V) (v : V) :
    IsDominating D v = (closedOutNeighborhood D v = Set.univ) := rfl
@[simp, grind =] theorem isDominating_iff {v : V} :
    IsDominating D v ↔ closedOutNeighborhood D v = Set.univ := .rfl
theorem isDominating_iff_forall {v : V} :
    IsDominating D v ↔ ∀ w : V, w = v ∨ D.Adj v w := by
  simp [Set.eq_univ_iff_forall]

/-- A vertex `v` is a source in `S` if `S` is contained in `closedOutNeighborhood D v`. -/
@[expose, nolint defsWithUnderscore] def IsSourceIn (D : Digraph V) (v : V) (S : Set V) : Prop :=
  S ⊆ closedOutNeighborhood D v
lemma isSourceIn_def (D : Digraph V) (v : V) (S : Set V) :
    IsSourceIn D v S = (S ⊆ closedOutNeighborhood D v) := rfl
@[simp, grind =] theorem isSourceIn_iff {v : V} {S : Set V} :
    IsSourceIn D v S ↔ S ⊆ closedOutNeighborhood D v := .rfl
theorem isSourceIn_iff_forall {v : V} {S : Set V} :
    IsSourceIn D v S ↔ ∀ w ∈ S, w = v ∨ D.Adj v w := by
  simp [Set.subset_def]

/-- The robber is trapped at `v` in `D` when `v` has empty out-neighborhood. -/
@[expose, nolint defsWithUnderscore]
def IsTrapped (D : Digraph V) (v : V) : Prop := D.outNeighborSet v = ∅
lemma isTrapped_def (D : Digraph V) (v : V) : IsTrapped D v = (D.outNeighborSet v = ∅) := rfl
@[simp, grind =] theorem isTrapped_iff {v : V} : IsTrapped D v ↔ D.outNeighborSet v = ∅ := .rfl
theorem isTrapped_iff_forall_not_adj {v : V} : IsTrapped D v ↔ ∀ w, ¬ D.Adj v w := by
  rw [isTrapped_def, Set.eq_empty_iff_forall_notMem]; simp only [Digraph.mem_outNeighborSet_iff]
theorem isTrapped_iff_isSink {v : V} : IsTrapped D v ↔ D.IsSink v :=
  D.isSink_iff_outNeighborSet_eq_empty.symm
theorem isTrapped_iff_outDegree_eq_zero [Fintype V] {v : V} :
    IsTrapped D v ↔ D.outDegree v = 0 :=
  isTrapped_iff_isSink.trans D.isSink_iff_outDegree_eq_zero

end NeighborhoodsAndPredicates

/-! ### 2. Push Operation, Push Calculus, Iterated Push, and Subset Push -/

section PushOperation
variable {V : Type*} {D : Digraph V}

private lemma xor_iff_or {P Q : Prop} : Xor P Q ↔ (P ∧ ¬ Q) ∨ (Q ∧ ¬ P) := .rfl

/-- Pushing a vertex `v` in a digraph `D` reverses the orientation of every non-loop arc incident
to `v` and leaves all other arcs unchanged. -/
@[expose, nolint defsWithUnderscore] def pushVertex (D : Digraph V) (v : V) : Digraph V where
  Adj x y := (Xor (x = v) (y = v) ∧ D.Adj y x) ∨ (¬ Xor (x = v) (y = v) ∧ D.Adj x y)

lemma pushVertex_def (D : Digraph V) (v : V) :
    pushVertex D v =
      ⟨fun x y ↦ (Xor (x = v) (y = v) ∧ D.Adj y x) ∨
        (¬ Xor (x = v) (y = v) ∧ D.Adj x y)⟩ := rfl

@[simp, grind =] theorem pushVertex_adj (D : Digraph V) (v x y : V) :
    (pushVertex D v).Adj x y ↔
      (Xor (x = v) (y = v) ∧ D.Adj y x) ∨ (¬ Xor (x = v) (y = v) ∧ D.Adj x y) := .rfl

/-- Pushing `v` reverses arcs between `v` and any distinct vertex `u` (left endpoint `v`). -/
theorem pushVertex_adj_self_left {u v : V} (hne : u ≠ v) :
    (pushVertex D v).Adj v u ↔ D.Adj u v := by simp [pushVertex_adj, xor_iff_or, hne]

/-- Pushing `v` reverses arcs between any distinct vertex `u` and `v` (right endpoint `v`). -/
theorem pushVertex_adj_self_right {u v : V} (hne : u ≠ v) :
    (pushVertex D v).Adj u v ↔ D.Adj v u := by simp [pushVertex_adj, xor_iff_or, hne]

/-- Pushing `v` preserves adjacency between vertices `x ≠ v` and `y ≠ v`. -/
theorem pushVertex_adj_of_ne {v x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (pushVertex D v).Adj x y ↔ D.Adj x y := by simp [pushVertex_adj, hx, hy]

theorem pushVertex_adj_diag (D : Digraph V) (v w : V) :
    (pushVertex D v).Adj w w ↔ D.Adj w w := by simp [pushVertex_adj]

/-- Pushing the same vertex `v` twice recovers `D`. -/
@[simp, grind =] theorem pushVertex_self (D : Digraph V) (v : V) :
    pushVertex (pushVertex D v) v = D := by
  ext x y; simp only [pushVertex_adj, xor_iff_or]
  set P := x = v; set Q := y = v
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem pushVertex_involutive (v : V) :
    Function.Involutive (fun D : Digraph V ↦ pushVertex D v) := fun D ↦ pushVertex_self D v

/-- Pushing vertices commutes: pushing `u` then `v` equals pushing `v` then `u`. -/
theorem pushVertex_comm (D : Digraph V) (u v : V) :
    pushVertex (pushVertex D u) v = pushVertex (pushVertex D v) u := by
  ext x y; simp only [pushVertex_adj, xor_iff_or]
  set P₁ := x = u; set Q₁ := y = u; set P₂ := x = v; set Q₂ := y = v
  by_cases h1 : P₁ <;> by_cases h2 : Q₁ <;> by_cases h3 : P₂ <;> by_cases h4 : Q₂ <;>
    simp [h1, h2, h3, h4]

@[simp] theorem isLoopless_pushVertex_iff {v : V} :
    (pushVertex D v).IsLoopless ↔ D.IsLoopless := by
  simp only [Digraph.isLoopless_iff, pushVertex_adj_diag]

private lemma isOriented_pushVertex_of_isOriented {v : V} (hD : D.IsOriented) :
    (pushVertex D v).IsOriented := by
  rw [Digraph.isOriented_iff]; intro x y hxy hyx
  have h1 : D.Adj x y → ¬ D.Adj y x := fun h ↦ hD.not_adj_symm h
  simp only [pushVertex_adj, xor_iff_or] at hxy hyx
  set P := x = v; set Q := y = v
  by_cases hp : P <;> by_cases hq : Q <;> tauto

@[simp] theorem isOriented_pushVertex_iff {v : V} :
    (pushVertex D v).IsOriented ↔ D.IsOriented :=
  ⟨fun h ↦ pushVertex_self D v ▸ isOriented_pushVertex_of_isOriented h,
    isOriented_pushVertex_of_isOriented⟩

@[simp] theorem toSimpleGraphInclusive_pushVertex (D : Digraph V) (v : V) :
    (pushVertex D v).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, pushVertex_adj, xor_iff_or]
  set P := x = v; set Q := y = v
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, or_comm]

@[simp] theorem isOrientationOf_pushVertex_iff {v : V} {G : SimpleGraph V} :
    (pushVertex D v).IsOrientationOf G ↔ D.IsOrientationOf G := by
  simp only [Digraph.isOrientationOf_iff, isOriented_pushVertex_iff,
    toSimpleGraphInclusive_pushVertex]

/-- Pushing a vertex outside `S` leaves the induced subdigraph on `S` unchanged. -/
theorem induce_pushVertex_of_notMem {S : Set V} {v : V} (hv : v ∉ S) :
    (pushVertex D v).induce S = D.induce S := by
  ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [Digraph.induce_adj]
  exact pushVertex_adj_of_ne (fun h ↦ hv (h ▸ hx)) (fun h ↦ hv (h ▸ hy))

/-- Pushing a vertex `v ∈ S` commutes with restricting to the induced subdigraph on `S`. -/
theorem induce_pushVertex_of_mem {S : Set V} {v : V} (hv : v ∈ S) :
    (pushVertex D v).induce S = pushVertex (D.induce S) ⟨v, hv⟩ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [Digraph.induce_adj, pushVertex_adj, Subtype.mk.injEq]

/-- In a loopless digraph, pushing `v` swaps its out-neighborhood to `D.inNeighborSet v`. -/
theorem outNeighborSet_pushVertex_self (hD : D.IsLoopless) (v : V) :
    (pushVertex D v).outNeighborSet v = D.inNeighborSet v := by
  ext w; simp only [Digraph.mem_outNeighborSet_iff, Digraph.mem_inNeighborSet_iff]
  by_cases hw : w = v
  · subst hw
    exact iff_of_false ((isLoopless_pushVertex_iff.mpr hD).not_adj_self w) (hD.not_adj_self w)
  · exact pushVertex_adj_self_left hw

/-- In a loopless digraph, pushing `v` swaps its in-neighborhood to `D.outNeighborSet v`. -/
theorem inNeighborSet_pushVertex_self (hD : D.IsLoopless) (v : V) :
    (pushVertex D v).inNeighborSet v = D.outNeighborSet v := by
  have h := outNeighborSet_pushVertex_self ((isLoopless_pushVertex_iff (v := v)).mpr hD) v
  rw [pushVertex_self] at h; exact h.symm

theorem outDegree_pushVertex_self [Fintype V] (hD : D.IsLoopless) (v : V) :
    (pushVertex D v).outDegree v = D.inDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.inDegree_eq_ncard, outNeighborSet_pushVertex_self hD]

theorem inDegree_pushVertex_self [Fintype V] (hD : D.IsLoopless) (v : V) :
    (pushVertex D v).inDegree v = D.outDegree v := by
  rw [Digraph.inDegree_eq_ncard, Digraph.outDegree_eq_ncard, inNeighborSet_pushVertex_self hD]

/-- In an orientation `D` of a finite simple graph `G`, pushing `v` changes its out-degree from
`D.outDegree v` to `G.degree v - D.outDegree v`. -/
theorem IsOrientationOf.outDegree_pushVertex_self [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hD : D.IsOrientationOf G) (v : V) :
    (pushVertex D v).outDegree v = G.degree v - D.outDegree v := by
  have hsum := hD.outDegree_add_inDegree v
  rw [Papers.arxiv_2505_21450.outDegree_pushVertex_self hD.isLoopless]; omega

/-- Pushing an out-neighbor `w` of `v` in an oriented digraph removes `w` from `v`'s
out-neighborhood. -/
theorem outNeighborSet_pushVertex_of_adj (hD : D.IsOriented) {v w : V} (hvw : D.Adj v w) :
    (pushVertex D w).outNeighborSet v = D.outNeighborSet v \ {w} := by
  have hne : v ≠ w := hD.isLoopless.ne_of_adj hvw
  ext x; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hx : x = w
  · subst hx; rw [pushVertex_adj_self_right hne]
    exact ⟨fun hwv ↦ (hD.not_adj_symm hvw hwv).elim, fun h ↦ (h.2 rfl).elim⟩
  · rw [pushVertex_adj_of_ne hne hx]; exact ⟨fun hvx ↦ ⟨hvx, hx⟩, fun h ↦ h.1⟩

/-- Pushing an out-neighbor `w` of `v` in an oriented digraph inserts `w` into `v`'s
in-neighborhood. -/
theorem inNeighborSet_pushVertex_of_adj (hD : D.IsOriented) {v w : V} (hvw : D.Adj v w) :
    (pushVertex D w).inNeighborSet v = insert w (D.inNeighborSet v) := by
  have hne : v ≠ w := hD.isLoopless.ne_of_adj hvw
  ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_insert_iff]
  by_cases hx : x = w
  · subst hx; rw [pushVertex_adj_self_left hne]; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ hvw⟩
  · rw [pushVertex_adj_of_ne hx hne]; exact ⟨.inr, fun h ↦ h.resolve_left hx⟩

theorem outDegree_pushVertex_of_adj [Fintype V] (hD : D.IsOriented) {v w : V} (hvw : D.Adj v w) :
    (pushVertex D w).outDegree v = D.outDegree v - 1 := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    outNeighborSet_pushVertex_of_adj hD hvw]
  have hins : insert w (D.outNeighborSet v \ {w}) = D.outNeighborSet v :=
    Set.insert_sdiff_self_of_mem hvw
  have hcard : (insert w (D.outNeighborSet v \ {w})).ncard =
      (D.outNeighborSet v \ {w}).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) (Set.toFinite _)
  rw [hins] at hcard; omega

/-- Pushing an in-neighbor `w` of `v` in an oriented digraph inserts `w` into `v`'s
out-neighborhood. -/
theorem outNeighborSet_pushVertex_of_adj_rev (hD : D.IsOriented) {v w : V} (hwv : D.Adj w v) :
    (pushVertex D w).outNeighborSet v = insert w (D.outNeighborSet v) := by
  have hne : v ≠ w := (hD.isLoopless.ne_of_adj hwv).symm
  ext x; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff]
  by_cases hx : x = w
  · subst hx; rw [pushVertex_adj_self_right hne]; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ hwv⟩
  · rw [pushVertex_adj_of_ne hne hx]; exact ⟨.inr, fun h ↦ h.resolve_left hx⟩

/-- Pushing an in-neighbor `w` of `v` in an oriented digraph removes `w` from `v`'s
in-neighborhood. -/
theorem inNeighborSet_pushVertex_of_adj_rev (hD : D.IsOriented) {v w : V} (hwv : D.Adj w v) :
    (pushVertex D w).inNeighborSet v = D.inNeighborSet v \ {w} := by
  have hne : v ≠ w := (hD.isLoopless.ne_of_adj hwv).symm
  ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hx : x = w
  · subst hx; rw [pushVertex_adj_self_left hne]
    exact ⟨fun hvw ↦ (hD.not_adj_symm hwv hvw).elim, fun h ↦ (h.2 rfl).elim⟩
  · rw [pushVertex_adj_of_ne hx hne]; exact ⟨fun hxv ↦ ⟨hxv, hx⟩, fun h ↦ h.1⟩

theorem outDegree_pushVertex_of_adj_rev [Fintype V] (hD : D.IsOriented) {v w : V}
    (hwv : D.Adj w v) : (pushVertex D w).outDegree v = D.outDegree v + 1 := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    outNeighborSet_pushVertex_of_adj_rev hD hwv]
  exact Set.ncard_insert_of_notMem (hD.not_adj_symm hwv) (Set.toFinite _)

/-- Pushing a vertex `w ≠ v` non-adjacent to `v` in both directions preserves neighborhoods. -/
theorem outNeighborSet_pushVertex_of_not_adj {v w : V} (hne : w ≠ v)
    (h1 : ¬ D.Adj v w) (h2 : ¬ D.Adj w v) :
    (pushVertex D w).outNeighborSet v = D.outNeighborSet v := by
  ext x; simp only [Digraph.mem_outNeighborSet_iff]
  by_cases hx : x = w
  · subst hx; rw [pushVertex_adj_self_right hne.symm]
    exact ⟨fun h ↦ (h2 h).elim, fun h ↦ (h1 h).elim⟩
  · exact pushVertex_adj_of_ne hne.symm hx

theorem inNeighborSet_pushVertex_of_not_adj {v w : V} (hne : w ≠ v)
    (h1 : ¬ D.Adj v w) (h2 : ¬ D.Adj w v) :
    (pushVertex D w).inNeighborSet v = D.inNeighborSet v := by
  ext x; simp only [Digraph.mem_inNeighborSet_iff]
  by_cases hx : x = w
  · subst hx; rw [pushVertex_adj_self_left hne.symm]
    exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
  · exact pushVertex_adj_of_ne hx hne.symm

theorem outDegree_pushVertex_of_not_adj [Fintype V] {v w : V} (hne : w ≠ v)
    (h1 : ¬ D.Adj v w) (h2 : ¬ D.Adj w v) :
    (pushVertex D w).outDegree v = D.outDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    outNeighborSet_pushVertex_of_not_adj hne h1 h2]

theorem IsOrientationOf.outNeighborSet_pushVertex_of_not_adj {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {v w : V} (hne : w ≠ v) (hnadj : ¬ G.Adj v w) :
    (pushVertex D w).outNeighborSet v = D.outNeighborSet v :=
  Papers.arxiv_2505_21450.outNeighborSet_pushVertex_of_not_adj hne
    (fun h ↦ hnadj (hD.adj_of_adj h)) (fun h ↦ hnadj (hD.adj_of_adj h).symm)

theorem IsOrientationOf.outDegree_pushVertex_of_not_adj [Fintype V] {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {v w : V} (hne : w ≠ v) (hnadj : ¬ G.Adj v w) :
    (pushVertex D w).outDegree v = D.outDegree v :=
  Papers.arxiv_2505_21450.outDegree_pushVertex_of_not_adj hne
    (fun h ↦ hnadj (hD.adj_of_adj h)) (fun h ↦ hnadj (hD.adj_of_adj h).symm)

/-- Sequentially pushing a list of vertices `L` in `D` from left to right. -/
@[expose, nolint defsWithUnderscore]
def pushList (D : Digraph V) (L : List V) : Digraph V := L.foldl pushVertex D
lemma pushList_def (D : Digraph V) (L : List V) : pushList D L = L.foldl pushVertex D := rfl
@[simp] theorem pushList_nil (D : Digraph V) : pushList D [] = D := rfl
@[simp] theorem pushList_cons (D : Digraph V) (v : V) (L : List V) :
    pushList D (v :: L) = pushList (pushVertex D v) L := rfl
@[simp] theorem pushList_append (D : Digraph V) (L₁ L₂ : List V) :
    pushList D (L₁ ++ L₂) = pushList (pushList D L₁) L₂ := List.foldl_append

@[simp] theorem pushList_reverse_self (D : Digraph V) (L : List V) :
    pushList (pushList D L) L.reverse = D := by
  induction L generalizing D with
  | nil => rfl
  | cons v t ih =>
    simp only [pushList_cons, List.reverse_cons, pushList_append, pushList_nil,
      ih (pushVertex D v), pushVertex_self]

@[simp] theorem isOriented_pushList_iff (L : List V) :
    (pushList D L).IsOriented ↔ D.IsOriented := by
  induction L generalizing D with
  | nil => rfl
  | cons v t ih => exact (ih (D := pushVertex D v)).trans isOriented_pushVertex_iff

@[simp] theorem isOrientationOf_pushList_iff (L : List V) {G : SimpleGraph V} :
    (pushList D L).IsOrientationOf G ↔ D.IsOrientationOf G := by
  induction L generalizing D with
  | nil => rfl
  | cons v t ih => exact (ih (D := pushVertex D v)).trans isOrientationOf_pushVertex_iff

/-- Pushing a list of vertices disjoint from `S` leaves the induced subdigraph on `S` unchanged. -/
theorem induce_pushList_of_disjoint {L : List V} {S : Set V} (h : ∀ x ∈ L, x ∉ S) :
    (pushList D L).induce S = D.induce S := by
  induction L generalizing D with
  | nil => rfl
  | cons v t ih =>
    rw [pushList_cons, ih (fun x hx ↦ h x (List.mem_cons_of_mem v hx)),
      induce_pushVertex_of_notMem (h v List.mem_cons_self)]

/-- Simultaneously pushing a vertex subset `S ⊆ V`, reversing every arc crossing the cut
`(S, Sᶜ)` and preserving every arc internal to `S` or `Sᶜ`. -/
@[expose, nolint defsWithUnderscore] def pushSet (D : Digraph V) (S : Set V) : Digraph V where
  Adj x y := (Xor (x ∈ S) (y ∈ S) ∧ D.Adj y x) ∨ (¬ Xor (x ∈ S) (y ∈ S) ∧ D.Adj x y)

lemma pushSet_def (D : Digraph V) (S : Set V) :
    pushSet D S =
      ⟨fun x y ↦ (Xor (x ∈ S) (y ∈ S) ∧ D.Adj y x) ∨
        (¬ Xor (x ∈ S) (y ∈ S) ∧ D.Adj x y)⟩ := rfl

@[simp, grind =] theorem pushSet_adj (D : Digraph V) (S : Set V) (x y : V) :
    (pushSet D S).Adj x y ↔
      (Xor (x ∈ S) (y ∈ S) ∧ D.Adj y x) ∨ (¬ Xor (x ∈ S) (y ∈ S) ∧ D.Adj x y) := .rfl

@[simp] theorem pushSet_empty (D : Digraph V) : pushSet D ∅ = D := by
  ext x y; simp [pushSet_adj]

theorem pushSet_singleton (D : Digraph V) (v : V) : pushSet D {v} = pushVertex D v := by
  ext x y; simp [pushSet_adj, pushVertex_adj]

@[simp] theorem pushSet_self (D : Digraph V) (S : Set V) : pushSet (pushSet D S) S = D := by
  ext x y; simp only [pushSet_adj, xor_iff_or]
  set P := x ∈ S; set Q := y ∈ S
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private lemma pushSet_insert_of_notMem {S : Set V} {v : V} (hv : v ∉ S) (D : Digraph V) :
    pushSet D (insert v S) = pushSet (pushVertex D v) S := by
  ext x y; simp only [pushSet_adj, pushVertex_adj, Set.mem_insert_iff, xor_iff_or]
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · subst hxv hyv; simp
  · subst hxv; by_cases hyS : y ∈ S <;> simp [hv, hyv, hyS]
  · subst hyv; by_cases hxS : x ∈ S <;> simp [hv, hxv, hxS]
  · set P := x ∈ S; set Q := y ∈ S
    by_cases hp : P <;> by_cases hq : Q <;> simp [hxv, hyv, hp, hq]

/-- Pushing a duplicate-free list `L` equals pushing its underlying vertex set `{x | x ∈ L}`. -/
theorem pushList_eq_pushSet_of_nodup {L : List V} (hL : L.Nodup) (D : Digraph V) :
    pushList D L = pushSet D {x | x ∈ L} := by
  induction L generalizing D with
  | nil =>
    change D = pushSet D {x | x ∈ ([] : List V)}
    have hemp : {x : V | x ∈ ([] : List V)} = ∅ := by ext; simp
    rw [hemp, pushSet_empty]
  | cons v t ih =>
    obtain ⟨hv, ht⟩ := List.nodup_cons.mp hL
    have hins : {x : V | x ∈ v :: t} = insert v {x : V | x ∈ t} := by ext; simp
    rw [pushList_cons, ih ht (pushVertex D v), hins, pushSet_insert_of_notMem hv D]

/-- Every subset push by a finite set `S` is realized by pushing a list of vertices in `S`. -/
theorem exists_pushList_eq_pushSet {S : Set V} (hS : S.Finite) (D : Digraph V) :
    ∃ L : List V, (∀ x ∈ L, x ∈ S) ∧ pushList D L = pushSet D S := by
  let L : List V := hS.toFinset.toList
  have hmem : ∀ x : V, x ∈ L ↔ x ∈ S := fun x ↦ by simp [L, Finset.mem_toList, hS.mem_toFinset]
  have hset : {x : V | x ∈ L} = S := Set.ext hmem
  exact ⟨L, fun x hx ↦ (hmem x).mp hx,
    (pushList_eq_pushSet_of_nodup hS.toFinset.nodup_toList D).trans (congrArg (pushSet D) hset)⟩

private lemma isOriented_pushSet_of_isOriented {S : Set V} (hD : D.IsOriented) :
    (pushSet D S).IsOriented := by
  rw [Digraph.isOriented_iff]; intro x y hxy hyx
  have h1 : D.Adj x y → ¬ D.Adj y x := fun h ↦ hD.not_adj_symm h
  simp only [pushSet_adj, xor_iff_or] at hxy hyx
  set P := x ∈ S; set Q := y ∈ S
  by_cases hp : P <;> by_cases hq : Q <;> tauto

@[simp] theorem isOriented_pushSet_iff {S : Set V} : (pushSet D S).IsOriented ↔ D.IsOriented :=
  ⟨fun h ↦ pushSet_self D S ▸ isOriented_pushSet_of_isOriented h, isOriented_pushSet_of_isOriented⟩

@[simp] theorem toSimpleGraphInclusive_pushSet (D : Digraph V) (S : Set V) :
    (pushSet D S).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, pushSet_adj, xor_iff_or]
  set P := x ∈ S; set Q := y ∈ S
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, or_comm]

@[simp] theorem isOrientationOf_pushSet_iff {S : Set V} {G : SimpleGraph V} :
    (pushSet D S).IsOrientationOf G ↔ D.IsOrientationOf G := by
  simp only [Digraph.isOrientationOf_iff, isOriented_pushSet_iff, toSimpleGraphInclusive_pushSet]

/-- `IsPushReachable D D'` holds when `D'` can be obtained from `D` by pushing a finite sequence
of vertices. -/
@[expose, nolint defsWithUnderscore]
def IsPushReachable (D D' : Digraph V) : Prop := ∃ L : List V, pushList D L = D'
lemma isPushReachable_def (D D' : Digraph V) :
    IsPushReachable D D' = ∃ L : List V, pushList D L = D' := rfl
@[grind =] theorem isPushReachable_iff {D D' : Digraph V} :
    IsPushReachable D D' ↔ ∃ L : List V, pushList D L = D' := .rfl
@[refl] theorem IsPushReachable.refl (D : Digraph V) : IsPushReachable D D := ⟨[], rfl⟩
theorem IsPushReachable.of_pushVertex (D : Digraph V) (v : V) :
    IsPushReachable D (pushVertex D v) := ⟨[v], rfl⟩
theorem IsPushReachable.of_pushSet {S : Set V} (hS : S.Finite) (D : Digraph V) :
    IsPushReachable D (pushSet D S) :=
  let ⟨L, _, hL⟩ := exists_pushList_eq_pushSet hS D; ⟨L, hL⟩
@[symm] theorem IsPushReachable.symm {D D' : Digraph V} (h : IsPushReachable D D') :
    IsPushReachable D' D := let ⟨L, hL⟩ := h; ⟨L.reverse, hL ▸ pushList_reverse_self D L⟩
@[trans] theorem IsPushReachable.trans {D₁ D₂ D₃ : Digraph V}
    (h₁₂ : IsPushReachable D₁ D₂) (h₂₃ : IsPushReachable D₂ D₃) : IsPushReachable D₁ D₃ := by
  obtain ⟨L₁, rfl⟩ := h₁₂; obtain ⟨L₂, rfl⟩ := h₂₃; exact ⟨L₁ ++ L₂, pushList_append D₁ L₁ L₂⟩
theorem IsPushReachable.isOrientationOf_iff {D D' : Digraph V} (h : IsPushReachable D D')
    {G : SimpleGraph V} : D.IsOrientationOf G ↔ D'.IsOrientationOf G := by
  obtain ⟨L, rfl⟩ := h; exact (isOrientationOf_pushList_iff L).symm

end PushOperation

/-! ### 3. Pushing Cops and Robber Games and Cop Numbers -/

section PushGames
variable {V : Type*}

/-- A single-turn action by one cop: either moving to `target` (which may equal the cop's current
vertex to stay put) or pushing `vertex`. -/
inductive CopAction (V : Type*)
  | move (target : V)
  | push (vertex : V)

/-- Position of a cop initially at `c` after executing a `CopAction`. -/
@[expose, nolint defsWithUnderscore] def CopAction.nextPos (c : V) : CopAction V → V
  | .move u => u
  | .push _ => c

@[simp, grind =] theorem CopAction.nextPos_move (c u : V) : (CopAction.move u).nextPos c = u := rfl
@[simp, grind =] theorem CopAction.nextPos_push (c w : V) : (CopAction.push w).nextPos c = c := rfl

/-- Strong-push legality for a cop at `c` in `D`: move to `N⁺[c]` or push any vertex of `D`. -/
@[expose, nolint defsWithUnderscore]
def CopAction.IsStrongLegal (D : Digraph V) (c : V) : CopAction V → Prop
  | .move u => u = c ∨ D.Adj c u
  | .push _ => True

@[simp, grind =] theorem CopAction.isStrongLegal_move {D : Digraph V} {c u : V} :
    (CopAction.move u).IsStrongLegal D c ↔ u = c ∨ D.Adj c u := .rfl
@[simp] theorem CopAction.isStrongLegal_push (D : Digraph V) (c w : V) :
    (CopAction.push w).IsStrongLegal D c := trivial

/-- Weak-push legality for a cop at `c` in `D`: move to `N⁺[c]` or push the current vertex `c`. -/
@[expose, nolint defsWithUnderscore]
def CopAction.IsWeakLegal (D : Digraph V) (c : V) : CopAction V → Prop
  | .move u => u = c ∨ D.Adj c u
  | .push w => w = c

@[simp, grind =] theorem CopAction.isWeakLegal_move {D : Digraph V} {c u : V} :
    (CopAction.move u).IsWeakLegal D c ↔ u = c ∨ D.Adj c u := .rfl
@[simp, grind =] theorem CopAction.isWeakLegal_push {D : Digraph V} {c w : V} :
    (CopAction.push w).IsWeakLegal D c ↔ w = c := .rfl

/-- Classical (push-free) legality for a cop at `c` in `D`: move to `N⁺[c]`; pushes are forbidden.
-/
@[expose, nolint defsWithUnderscore]
def CopAction.IsClassicalLegal (D : Digraph V) (c : V) : CopAction V → Prop
  | .move u => u = c ∨ D.Adj c u
  | .push _ => False

@[simp, grind =] theorem CopAction.isClassicalLegal_move {D : Digraph V} {c u : V} :
    (CopAction.move u).IsClassicalLegal D c ↔ u = c ∨ D.Adj c u := .rfl
@[simp] theorem CopAction.isClassicalLegal_push (D : Digraph V) (c w : V) :
    ¬ (CopAction.push w).IsClassicalLegal D c := id

theorem CopAction.IsClassicalLegal.toWeak {D : Digraph V} {c : V} {a : CopAction V}
    (h : a.IsClassicalLegal D c) : a.IsWeakLegal D c := by
  cases a with | move u => exact h | push _ => exact h.elim

theorem CopAction.IsWeakLegal.toStrong {D : Digraph V} {c : V} {a : CopAction V}
    (h : a.IsWeakLegal D c) : a.IsStrongLegal D c := by
  cases a with | move u => exact h | push _ => trivial

/-- Digraph transformation caused by a single cop action. -/
@[expose, nolint defsWithUnderscore]
def applyOneCopAction (D : Digraph V) : CopAction V → Digraph V
  | .move _ => D
  | .push w => pushVertex D w

@[simp, grind =] theorem applyOneCopAction_move (D : Digraph V) (u : V) :
    applyOneCopAction D (.move u) = D := rfl
@[simp, grind =] theorem applyOneCopAction_push (D : Digraph V) (w : V) :
    applyOneCopAction D (.push w) = pushVertex D w := rfl
@[simp] theorem isOriented_applyOneCopAction_iff {D : Digraph V} {a : CopAction V} :
    (applyOneCopAction D a).IsOriented ↔ D.IsOriented := by cases a <;> simp
@[simp] theorem isOrientationOf_applyOneCopAction_iff {D : Digraph V} {a : CopAction V}
    {G : SimpleGraph V} :
    (applyOneCopAction D a).IsOrientationOf G ↔ D.IsOrientationOf G := by cases a <;> simp

/-- Joint digraph update from simultaneous actions `acts : Fin k → CopAction V` of `k` cops. -/
@[expose, nolint defsWithUnderscore]
def applyCopActions {k : ℕ} (D : Digraph V) (acts : Fin k → CopAction V) : Digraph V :=
  (List.finRange k).foldl (fun acc i ↦ applyOneCopAction acc (acts i)) D

lemma applyCopActions_def {k : ℕ} (D : Digraph V) (acts : Fin k → CopAction V) :
    applyCopActions D acts =
      (List.finRange k).foldl (fun acc i ↦ applyOneCopAction acc (acts i)) D := rfl
@[simp] theorem applyCopActions_zero (D : Digraph V) (acts : Fin 0 → CopAction V) :
    applyCopActions D acts = D := rfl
@[simp] theorem applyCopActions_one (D : Digraph V) (acts : Fin 1 → CopAction V) :
    applyCopActions D acts = applyOneCopAction D (acts 0) := rfl

@[simp] theorem isOrientationOf_applyCopActions_iff {k : ℕ} {D : Digraph V}
    {acts : Fin k → CopAction V} {G : SimpleGraph V} :
    (applyCopActions D acts).IsOrientationOf G ↔ D.IsOrientationOf G := by
  rw [applyCopActions_def]
  generalize List.finRange k = L
  induction L generalizing D with
  | nil => rfl
  | cons i t ih =>
    rw [List.foldl_cons]
    exact (ih (D := applyOneCopAction D (acts i))).trans isOrientationOf_applyOneCopAction_iff

private lemma applyCopActions_of_forall_move {k : ℕ} (D : Digraph V)
    {acts : Fin k → CopAction V} (h : ∀ i, ∃ u, acts i = .move u) :
    applyCopActions D acts = D := by
  rw [applyCopActions_def]
  generalize List.finRange k = L
  induction L generalizing D with
  | nil => rfl
  | cons i t ih =>
    obtain ⟨u, hu⟩ := h i; simp only [List.foldl_cons, hu, applyOneCopAction_move]; exact ih D

/-- Joint cop positions after executing `acts : Fin k → CopAction V` from `c : Fin k → V`. -/
@[expose, nolint defsWithUnderscore]
def nextCopPos {k : ℕ} (c : Fin k → V) (acts : Fin k → CopAction V) : Fin k → V :=
  fun i ↦ (acts i).nextPos (c i)
lemma nextCopPos_def {k : ℕ} (c : Fin k → V) (acts : Fin k → CopAction V) :
    nextCopPos c acts = fun i ↦ (acts i).nextPos (c i) := rfl
@[simp, grind =] theorem nextCopPos_apply {k : ℕ} (c : Fin k → V) (acts : Fin k → CopAction V)
    (i : Fin k) : nextCopPos c acts i = (acts i).nextPos (c i) := rfl

/-- Inductive winning-position predicate for `k` cops with strong push ability against a robber
without push ability. -/
inductive StrongPushCapturesFrom {k : ℕ} : Digraph V → (Fin k → V) → V → Prop
  | step {D : Digraph V} {c : Fin k → V} {r : V} (acts : Fin k → CopAction V)
      (hleg : ∀ i, (acts i).IsStrongLegal D (c i))
      (hnext : r ∉ Set.range (nextCopPos c acts) →
        ∀ r' : V, (r' = r ∨ (applyCopActions D acts).Adj r r') →
          StrongPushCapturesFrom (applyCopActions D acts) (nextCopPos c acts) r') :
      StrongPushCapturesFrom D c r

/-- Inductive winning-position predicate for `k` cops with weak push ability against a robber
without push ability. -/
inductive WeakPushCapturesFrom {k : ℕ} : Digraph V → (Fin k → V) → V → Prop
  | step {D : Digraph V} {c : Fin k → V} {r : V} (acts : Fin k → CopAction V)
      (hleg : ∀ i, (acts i).IsWeakLegal D (c i))
      (hnext : r ∉ Set.range (nextCopPos c acts) →
        ∀ r' : V, (r' = r ∨ (applyCopActions D acts).Adj r r') →
          WeakPushCapturesFrom (applyCopActions D acts) (nextCopPos c acts) r') :
      WeakPushCapturesFrom D c r

/-- Inductive winning-position predicate for `k` cops without push ability (classical oriented
Cops and Robber). -/
inductive ClassicalCapturesFrom {k : ℕ} : Digraph V → (Fin k → V) → V → Prop
  | step {D : Digraph V} {c : Fin k → V} {r : V} (acts : Fin k → CopAction V)
      (hleg : ∀ i, (acts i).IsClassicalLegal D (c i))
      (hnext : r ∉ Set.range (nextCopPos c acts) →
        ∀ r' : V, (r' = r ∨ (applyCopActions D acts).Adj r r') →
          ClassicalCapturesFrom (applyCopActions D acts) (nextCopPos c acts) r') :
      ClassicalCapturesFrom D c r

theorem ClassicalCapturesFrom.toWeak {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (h : ClassicalCapturesFrom D c r) : WeakPushCapturesFrom D c r := by
  induction h with | step acts hleg _ ih => exact .step acts (fun i ↦ (hleg i).toWeak) ih

theorem WeakPushCapturesFrom.toStrong {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (h : WeakPushCapturesFrom D c r) : StrongPushCapturesFrom D c r := by
  induction h with | step acts hleg _ ih => exact .step acts (fun i ↦ (hleg i).toStrong) ih

theorem ClassicalCapturesFrom.of_mem_range {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : ClassicalCapturesFrom D c r :=
  .step (fun i ↦ .move (c i)) (fun _ ↦ .inl rfl) fun hnot ↦ (hnot hr).elim

theorem WeakPushCapturesFrom.of_mem_range {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : WeakPushCapturesFrom D c r :=
  (ClassicalCapturesFrom.of_mem_range hr).toWeak

theorem StrongPushCapturesFrom.of_mem_range {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : StrongPushCapturesFrom D c r :=
  (WeakPushCapturesFrom.of_mem_range hr).toStrong

/-- Without push ability, `ClassicalCapturesFrom D c r` is equivalent to `PaperLib`'s speed-`1`
pursuit game `D.CopCapturesFrom 1 c r`. -/
theorem classicalCapturesFrom_iff_copCapturesFrom {k : ℕ} {D : Digraph V} {c : Fin k → V}
    {r : V} : ClassicalCapturesFrom D c r ↔ D.CopCapturesFrom 1 c r := by
  constructor
  · intro h
    induction h with
    | @step D c r acts hleg _ ih =>
      have hmove_form : ∀ i, acts i = .move (nextCopPos c acts i) := fun i ↦ by
        have hi_leg := hleg i
        cases hi : acts i with
        | move u => simp [nextCopPos, hi]
        | push w => rw [hi] at hi_leg; exact hi_leg.elim
      have hact_eq : applyCopActions D acts = D :=
        applyCopActions_of_forall_move D fun i ↦ ⟨_, hmove_form i⟩
      have hleg_move : D.IsLegalCopMove c (nextCopPos c acts) :=
        Digraph.isLegalCopMove_iff.mpr fun i ↦ by
          have hi := hleg i; rw [hmove_form i, CopAction.isClassicalLegal_move] at hi; exact hi
      refine .step (nextCopPos c acts) hleg_move fun r' hr' ↦ ?_
      have hr_not : r ∉ Set.range (nextCopPos c acts) := hr'.left_notMem
      obtain ⟨n, hn, hw⟩ := Digraph.robberReachable_iff.mp hr'
      have hn1 : n ≤ 1 := Nat.cast_le.mp hn
      have hstep_r : r' = r ∨ D.Adj r r' := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
        · exact .inl (Digraph.avoidWalk_zero_iff.mp hw).1.symm
        · cases hw with
          | step _ hrr' hw0 => exact .inr ((Digraph.avoidWalk_zero_iff.mp hw0).1 ▸ hrr')
      simpa only [hact_eq] using ih hr_not r' (hact_eq.symm ▸ hstep_r)
  · intro h
    induction h with
    | @step c r c' hmove _ ih =>
      let acts : Fin k → CopAction V := fun i ↦ .move (c' i)
      have hnext_eq : nextCopPos c acts = c' := rfl
      have hact_eq : applyCopActions D acts = D :=
        applyCopActions_of_forall_move D fun i ↦ ⟨c' i, rfl⟩
      refine .step acts (fun i ↦ Digraph.isLegalCopMove_iff.mp hmove i) fun hr_not r' hr' ↦ ?_
      simp only [hact_eq, hnext_eq] at hr' hr_not ⊢
      by_cases hr'_in : r' ∈ Set.range c'
      · exact .of_mem_range hr'_in
      · refine ih r' (Digraph.robberReachable_iff.mpr ?_)
        rcases hr' with rfl | hadj
        · exact ⟨0, zero_le, .refl hr_not⟩
        · exact ⟨1, le_rfl, .step hr_not hadj (.refl hr'_in)⟩

/-- Robber evasion invariant for the strong-push game. -/
theorem not_strongPushCapturesFrom_of_invariant {k : ℕ}
    (I : Digraph V → (Fin k → V) → V → Prop)
    (hstep : ∀ E c r, I E c r → ∀ acts : Fin k → CopAction V,
      (∀ i, (acts i).IsStrongLegal E (c i)) →
      r ∉ Set.range (nextCopPos c acts) ∧
        ∃ r' : V, (r' = r ∨ (applyCopActions E acts).Adj r r') ∧
          I (applyCopActions E acts) (nextCopPos c acts) r')
    {D : Digraph V} {c : Fin k → V} {r : V} (hI : I D c r) :
    ¬ StrongPushCapturesFrom D c r := by
  intro hcap
  induction hcap with
  | step acts hleg _ ih =>
    obtain ⟨hr_not, r', hr', hI'⟩ := hstep _ _ _ hI acts hleg; exact ih hr_not r' hr' hI'

/-- `k` cops with strong push ability win on `D` if there is an initial placement `c₀` from which
they capture every initial robber position `r₀`. -/
@[expose, nolint defsWithUnderscore] def IsStrongPushCopWin (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c₀ : Fin k → V, ∀ r₀ : V, StrongPushCapturesFrom D c₀ r₀
lemma isStrongPushCopWin_def (D : Digraph V) (k : ℕ) :
    IsStrongPushCopWin D k = ∃ c₀ : Fin k → V, ∀ r₀ : V, StrongPushCapturesFrom D c₀ r₀ := rfl
@[simp, grind =] theorem isStrongPushCopWin_iff {D : Digraph V} {k : ℕ} :
    IsStrongPushCopWin D k ↔ ∃ c₀ : Fin k → V, ∀ r₀ : V, StrongPushCapturesFrom D c₀ r₀ := .rfl

/-- `k` cops with weak push ability win on `D` if there is an initial placement `c₀` from which
they capture every initial robber position `r₀`. -/
@[expose, nolint defsWithUnderscore] def IsWeakPushCopWin (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c₀ : Fin k → V, ∀ r₀ : V, WeakPushCapturesFrom D c₀ r₀
lemma isWeakPushCopWin_def (D : Digraph V) (k : ℕ) :
    IsWeakPushCopWin D k = ∃ c₀ : Fin k → V, ∀ r₀ : V, WeakPushCapturesFrom D c₀ r₀ := rfl
@[simp, grind =] theorem isWeakPushCopWin_iff {D : Digraph V} {k : ℕ} :
    IsWeakPushCopWin D k ↔ ∃ c₀ : Fin k → V, ∀ r₀ : V, WeakPushCapturesFrom D c₀ r₀ := .rfl

theorem IsWeakPushCopWin.toStrong {D : Digraph V} {k : ℕ} (h : IsWeakPushCopWin D k) :
    IsStrongPushCopWin D k := let ⟨c₀, hc₀⟩ := h; ⟨c₀, fun r₀ ↦ (hc₀ r₀).toStrong⟩

theorem isCopWin_iff_exists_classicalCapturesFrom {D : Digraph V} {k : ℕ} :
    D.IsCopWin 1 k ↔ ∃ c₀ : Fin k → V, ∀ r₀ : V, ClassicalCapturesFrom D c₀ r₀ := by
  simp only [Digraph.isCopWin_iff, classicalCapturesFrom_iff_copCapturesFrom]

theorem IsWeakPushCopWin.of_isCopWin {D : Digraph V} {k : ℕ} (h : D.IsCopWin 1 k) :
    IsWeakPushCopWin D k := by
  obtain ⟨c₀, hc₀⟩ := isCopWin_iff_exists_classicalCapturesFrom.mp h
  exact ⟨c₀, fun r₀ ↦ (hc₀ r₀).toWeak⟩

/-- The strong-push cop number $\mathsf{c_{sp}}(\overrightarrow{G})$ of a finite digraph `D`. -/
@[expose, nolint unusedArguments defsWithUnderscore]
noncomputable def strongPushCopNumber [Finite V] (D : Digraph V) : ℕ :=
  sInf {k : ℕ | IsStrongPushCopWin D k}
lemma strongPushCopNumber_def [Finite V] (D : Digraph V) :
    strongPushCopNumber D = sInf {k : ℕ | IsStrongPushCopWin D k} := rfl

/-- The weak-push cop number $\mathsf{c_{wp}}(\overrightarrow{G})$ of a finite digraph `D`. -/
@[expose, nolint unusedArguments defsWithUnderscore]
noncomputable def weakPushCopNumber [Finite V] (D : Digraph V) : ℕ :=
  sInf {k : ℕ | IsWeakPushCopWin D k}
lemma weakPushCopNumber_def [Finite V] (D : Digraph V) :
    weakPushCopNumber D = sInf {k : ℕ | IsWeakPushCopWin D k} := rfl

/-- The classical oriented cop number $c(\overrightarrow{G})$ of a finite digraph `D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def copNumber [Finite V] (D : Digraph V) : ℕ := D.fastCopNumber 1
lemma copNumber_def [Finite V] (D : Digraph V) : copNumber D = D.fastCopNumber 1 := rfl

theorem isWeakPushCopWin_natCard [Finite V] (D : Digraph V) :
    IsWeakPushCopWin D (Nat.card V) := IsWeakPushCopWin.of_isCopWin (D.isCopWin_natCard 1)

theorem isStrongPushCopWin_natCard [Finite V] (D : Digraph V) :
    IsStrongPushCopWin D (Nat.card V) := (isWeakPushCopWin_natCard D).toStrong

theorem not_isStrongPushCopWin_zero [Nonempty V] (D : Digraph V) :
    ¬ IsStrongPushCopWin D 0 := by
  obtain ⟨r₀⟩ := ‹Nonempty V›; rintro ⟨c₀, hc₀⟩
  exact not_strongPushCapturesFrom_of_invariant (fun _ _ _ ↦ True)
    (fun _ _ r _ _ _ ↦ ⟨by simp, r, .inl rfl, trivial⟩) trivial (hc₀ r₀)

theorem not_isWeakPushCopWin_zero [Nonempty V] (D : Digraph V) : ¬ IsWeakPushCopWin D 0 :=
  fun h ↦ not_isStrongPushCopWin_zero D h.toStrong

private lemma applyCopActions_cons_move {k : ℕ} (D : Digraph V) (v₀ : V)
    (acts : Fin k → CopAction V) :
    applyCopActions D (Fin.cons (.move v₀) acts) = applyCopActions D acts := by
  rw [applyCopActions_def, applyCopActions_def, List.finRange_succ, List.foldl_cons,
    Fin.cons_zero, applyOneCopAction_move, List.foldl_map]
  simp only [Fin.cons_succ]

private lemma nextCopPos_cons_move {k : ℕ} (v₀ : V) (c : Fin k → V)
    (acts : Fin k → CopAction V) :
    nextCopPos (Fin.cons v₀ c) (Fin.cons (.move v₀) acts) = Fin.cons v₀ (nextCopPos c acts) := by
  ext j; refine Fin.cases ?_ ?_ j <;> simp [nextCopPos]

private lemma strongPushCapturesFrom_cons {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (v₀ : V) (h : StrongPushCapturesFrom D c r) :
    StrongPushCapturesFrom D (Fin.cons v₀ c) r := by
  induction h with
  | @step D c r acts hleg _ ih =>
    refine .step (Fin.cons (.move v₀) acts)
      (fun j ↦ Fin.cases (.inl rfl) (fun i ↦ hleg i) j) fun hr_not r' hr' ↦ ?_
    simp only [applyCopActions_cons_move, nextCopPos_cons_move] at hr_not hr' ⊢
    exact ih (fun ⟨i, hi⟩ ↦ hr_not ⟨i.succ, by simpa using hi⟩) r' hr'

private lemma weakPushCapturesFrom_cons {k : ℕ} {D : Digraph V} {c : Fin k → V} {r : V}
    (v₀ : V) (h : WeakPushCapturesFrom D c r) :
    WeakPushCapturesFrom D (Fin.cons v₀ c) r := by
  induction h with
  | @step D c r acts hleg _ ih =>
    refine .step (Fin.cons (.move v₀) acts)
      (fun j ↦ Fin.cases (.inl rfl) (fun i ↦ hleg i) j) fun hr_not r' hr' ↦ ?_
    simp only [applyCopActions_cons_move, nextCopPos_cons_move] at hr_not hr' ⊢
    exact ih (fun ⟨i, hi⟩ ↦ hr_not ⟨i.succ, by simpa using hi⟩) r' hr'

theorem IsStrongPushCopWin.mono [Nonempty V] {D : Digraph V} {k k' : ℕ} (hle : k ≤ k')
    (h : IsStrongPushCopWin D k) : IsStrongPushCopWin D k' := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  induction hle with
  | refl => exact h
  | step _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih; exact ⟨Fin.cons v₀ c₀, fun r₀ ↦ strongPushCapturesFrom_cons v₀ (hc₀ r₀)⟩

theorem IsWeakPushCopWin.mono [Nonempty V] {D : Digraph V} {k k' : ℕ} (hle : k ≤ k')
    (h : IsWeakPushCopWin D k) : IsWeakPushCopWin D k' := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  induction hle with
  | refl => exact h
  | step _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih; exact ⟨Fin.cons v₀ c₀, fun r₀ ↦ weakPushCapturesFrom_cons v₀ (hc₀ r₀)⟩

theorem isStrongPushCopWin_strongPushCopNumber [Finite V] (D : Digraph V) :
    IsStrongPushCopWin D (strongPushCopNumber D) :=
  Nat.sInf_mem (s := {k : ℕ | IsStrongPushCopWin D k}) ⟨Nat.card V, isStrongPushCopWin_natCard D⟩

theorem isWeakPushCopWin_weakPushCopNumber [Finite V] (D : Digraph V) :
    IsWeakPushCopWin D (weakPushCopNumber D) :=
  Nat.sInf_mem (s := {k : ℕ | IsWeakPushCopWin D k}) ⟨Nat.card V, isWeakPushCopWin_natCard D⟩

theorem strongPushCopNumber_le_of_isStrongPushCopWin [Finite V] {D : Digraph V} {k : ℕ}
    (h : IsStrongPushCopWin D k) : strongPushCopNumber D ≤ k := Nat.sInf_le h

theorem weakPushCopNumber_le_of_isWeakPushCopWin [Finite V] {D : Digraph V} {k : ℕ}
    (h : IsWeakPushCopWin D k) : weakPushCopNumber D ≤ k := Nat.sInf_le h

@[simp, grind =] theorem strongPushCopNumber_le_iff [Finite V] [Nonempty V] {D : Digraph V}
    {k : ℕ} : strongPushCopNumber D ≤ k ↔ IsStrongPushCopWin D k :=
  ⟨fun hle ↦ (isStrongPushCopWin_strongPushCopNumber D).mono hle,
    strongPushCopNumber_le_of_isStrongPushCopWin⟩

@[simp, grind =] theorem weakPushCopNumber_le_iff [Finite V] [Nonempty V] {D : Digraph V}
    {k : ℕ} : weakPushCopNumber D ≤ k ↔ IsWeakPushCopWin D k :=
  ⟨fun hle ↦ (isWeakPushCopWin_weakPushCopNumber D).mono hle,
    weakPushCopNumber_le_of_isWeakPushCopWin⟩

theorem one_le_strongPushCopNumber [Finite V] [Nonempty V] (D : Digraph V) :
    1 ≤ strongPushCopNumber D := by
  by_contra hlt; have h0 : strongPushCopNumber D = 0 := by omega
  exact not_isStrongPushCopWin_zero D (h0 ▸ isStrongPushCopWin_strongPushCopNumber D)

theorem one_le_weakPushCopNumber [Finite V] [Nonempty V] (D : Digraph V) :
    1 ≤ weakPushCopNumber D := by
  by_contra hlt; have h0 : weakPushCopNumber D = 0 := by omega
  exact not_isWeakPushCopWin_zero D (h0 ▸ isWeakPushCopWin_weakPushCopNumber D)

/-- Strong-push cop number never exceeds weak-push cop number:
$\mathsf{c_{sp}}(\overrightarrow{G}) \le \mathsf{c_{wp}}(\overrightarrow{G})$. -/
theorem strongPushCopNumber_le_weakPushCopNumber [Finite V] (D : Digraph V) :
    strongPushCopNumber D ≤ weakPushCopNumber D :=
  strongPushCopNumber_le_of_isStrongPushCopWin (isWeakPushCopWin_weakPushCopNumber D).toStrong

/-- Weak-push cop number never exceeds the classical oriented cop number:
$\mathsf{c_{wp}}(\overrightarrow{G}) \le c(\overrightarrow{G})$. -/
theorem weakPushCopNumber_le_copNumber [Finite V] (D : Digraph V) :
    weakPushCopNumber D ≤ copNumber D :=
  weakPushCopNumber_le_of_isWeakPushCopWin
    (IsWeakPushCopWin.of_isCopWin (D.isCopWin_fastCopNumber 1))

/-- Ergonomic 1-cop strong-push capture predicate. -/
inductive OneCopStrongCaptures : Digraph V → V → V → Prop
  | move {D : Digraph V} {c r : V} (c' : V) (hc' : c' = c ∨ D.Adj c c')
      (hnext : r ≠ c' → ∀ r' : V, (r' = r ∨ D.Adj r r') → OneCopStrongCaptures D c' r') :
      OneCopStrongCaptures D c r
  | push {D : Digraph V} {c r : V} (w : V)
      (hnext : r ≠ c → ∀ r' : V, (r' = r ∨ (pushVertex D w).Adj r r') →
        OneCopStrongCaptures (pushVertex D w) c r') :
      OneCopStrongCaptures D c r

/-- Ergonomic 1-cop weak-push capture predicate. -/
inductive OneCopWeakCaptures : Digraph V → V → V → Prop
  | move {D : Digraph V} {c r : V} (c' : V) (hc' : c' = c ∨ D.Adj c c')
      (hnext : r ≠ c' → ∀ r' : V, (r' = r ∨ D.Adj r r') → OneCopWeakCaptures D c' r') :
      OneCopWeakCaptures D c r
  | push {D : Digraph V} {c r : V}
      (hnext : r ≠ c → ∀ r' : V, (r' = r ∨ (pushVertex D c).Adj r r') →
        OneCopWeakCaptures (pushVertex D c) c r') :
      OneCopWeakCaptures D c r

theorem OneCopWeakCaptures.toStrong {D : Digraph V} {c r : V} (h : OneCopWeakCaptures D c r) :
    OneCopStrongCaptures D c r := by
  induction h with
  | move c' hc' _ ih => exact .move c' hc' ih
  | @push D c r _ ih => exact .push c ih

theorem OneCopWeakCaptures.of_eq {D : Digraph V} {c r : V} (h : r = c) :
    OneCopWeakCaptures D c r := .move c (.inl rfl) fun hne ↦ (hne h).elim
theorem OneCopStrongCaptures.of_eq {D : Digraph V} {c r : V} (h : r = c) :
    OneCopStrongCaptures D c r := (OneCopWeakCaptures.of_eq h).toStrong
theorem OneCopWeakCaptures.of_adj {D : Digraph V} {c r : V} (h : D.Adj c r) :
    OneCopWeakCaptures D c r := .move r (.inr h) fun hne ↦ (hne rfl).elim
theorem OneCopStrongCaptures.of_adj {D : Digraph V} {c r : V} (h : D.Adj c r) :
    OneCopStrongCaptures D c r := (OneCopWeakCaptures.of_adj h).toStrong

private lemma mem_range_fin_one_iff {f : Fin 1 → V} {r : V} :
    r ∈ Set.range f ↔ r = f 0 :=
  ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩

/-- Equivalence between `StrongPushCapturesFrom` for `k = 1` and `OneCopStrongCaptures`. -/
theorem strongPushCapturesFrom_fin_one_iff {D : Digraph V} {c : Fin 1 → V} {r : V} :
    StrongPushCapturesFrom D c r ↔ OneCopStrongCaptures D (c 0) r := by
  constructor
  · intro h
    induction h with
    | @step D c r acts hleg _ ih =>
      have h0 := hleg 0
      cases hact : acts 0 with
      | move c' =>
        rw [hact, CopAction.isStrongLegal_move] at h0
        refine .move c' h0 fun hne r' hr' ↦ ?_
        have hr_not : r ∉ Set.range (nextCopPos c acts) := by
          rw [mem_range_fin_one_iff, nextCopPos_apply, hact, CopAction.nextPos_move]; exact hne
        simpa [applyCopActions_one, nextCopPos_apply, hact] using
          ih hr_not r' (by simpa [applyCopActions_one, hact] using hr')
      | push w =>
        refine .push w fun hne r' hr' ↦ ?_
        have hr_not : r ∉ Set.range (nextCopPos c acts) := by
          rw [mem_range_fin_one_iff, nextCopPos_apply, hact, CopAction.nextPos_push]; exact hne
        simpa [applyCopActions_one, nextCopPos_apply, hact] using
          ih hr_not r' (by simpa [applyCopActions_one, hact] using hr')
  · suffices ∀ {D : Digraph V} {c₀ r : V},
        OneCopStrongCaptures D c₀ r → ∀ c : Fin 1 → V, c 0 = c₀ → StrongPushCapturesFrom D c r from
      fun h ↦ this h c rfl
    intro D c₀ r h
    induction h with
    | @move D c₀ r c' hc' _ ih =>
      intro c hc; subst hc
      refine .step (fun _ ↦ .move c') (fun i ↦ by rw [Fin.eq_zero i]; exact hc')
        fun hr_not r' hr' ↦ ?_
      exact ih (fun heq ↦ hr_not ⟨0, heq.symm⟩) r' (by simpa using hr') (fun _ ↦ c') rfl
    | @push D c₀ r w _ ih =>
      intro c hc; subst hc
      refine .step (fun _ ↦ .push w) (fun _ ↦ trivial) fun hr_not r' hr' ↦ ?_
      exact ih (fun heq ↦ hr_not ⟨0, heq.symm⟩) r' (by simpa using hr')
        (nextCopPos c (fun _ ↦ .push w)) rfl

/-- Equivalence between `WeakPushCapturesFrom` for `k = 1` and `OneCopWeakCaptures`. -/
theorem weakPushCapturesFrom_fin_one_iff {D : Digraph V} {c : Fin 1 → V} {r : V} :
    WeakPushCapturesFrom D c r ↔ OneCopWeakCaptures D (c 0) r := by
  constructor
  · intro h
    induction h with
    | @step D c r acts hleg _ ih =>
      have h0 := hleg 0
      cases hact : acts 0 with
      | move c' =>
        rw [hact, CopAction.isWeakLegal_move] at h0
        refine .move c' h0 fun hne r' hr' ↦ ?_
        have hr_not : r ∉ Set.range (nextCopPos c acts) := by
          rw [mem_range_fin_one_iff, nextCopPos_apply, hact, CopAction.nextPos_move]; exact hne
        simpa [applyCopActions_one, nextCopPos_apply, hact] using
          ih hr_not r' (by simpa [applyCopActions_one, hact] using hr')
      | push w =>
        rw [hact, CopAction.isWeakLegal_push] at h0; subst h0
        refine .push fun hne r' hr' ↦ ?_
        have hr_not : r ∉ Set.range (nextCopPos c acts) := by
          rw [mem_range_fin_one_iff, nextCopPos_apply, hact, CopAction.nextPos_push]; exact hne
        simpa [applyCopActions_one, nextCopPos_apply, hact] using
          ih hr_not r' (by simpa [applyCopActions_one, hact] using hr')
  · suffices ∀ {D : Digraph V} {c₀ r : V},
        OneCopWeakCaptures D c₀ r → ∀ c : Fin 1 → V, c 0 = c₀ → WeakPushCapturesFrom D c r from
      fun h ↦ this h c rfl
    intro D c₀ r h
    induction h with
    | @move D c₀ r c' hc' _ ih =>
      intro c hc; subst hc
      refine .step (fun _ ↦ .move c') (fun i ↦ by rw [Fin.eq_zero i]; exact hc')
        fun hr_not r' hr' ↦ ?_
      exact ih (fun heq ↦ hr_not ⟨0, heq.symm⟩) r' (by simpa using hr') (fun _ ↦ c') rfl
    | @push D c₀ r _ ih =>
      intro c hc; subst hc
      refine .step (fun _ ↦ .push (c 0)) (fun i ↦ by rw [Fin.eq_zero i]; rfl)
        fun hr_not r' hr' ↦ ?_
      exact ih (fun heq ↦ hr_not ⟨0, heq.symm⟩) r' (by simpa using hr')
        (nextCopPos c (fun _ ↦ .push (c 0))) rfl

theorem isStrongPushCopWin_one_iff {D : Digraph V} :
    IsStrongPushCopWin D 1 ↔ ∃ c₀ : V, ∀ r₀ : V, OneCopStrongCaptures D c₀ r₀ :=
  ⟨fun ⟨c₀, hc₀⟩ ↦ ⟨c₀ 0, fun r₀ ↦ strongPushCapturesFrom_fin_one_iff.mp (hc₀ r₀)⟩,
    fun ⟨c₀, hc₀⟩ ↦ ⟨fun _ ↦ c₀, fun r₀ ↦ strongPushCapturesFrom_fin_one_iff.mpr (hc₀ r₀)⟩⟩

theorem isWeakPushCopWin_one_iff {D : Digraph V} :
    IsWeakPushCopWin D 1 ↔ ∃ c₀ : V, ∀ r₀ : V, OneCopWeakCaptures D c₀ r₀ :=
  ⟨fun ⟨c₀, hc₀⟩ ↦ ⟨c₀ 0, fun r₀ ↦ weakPushCapturesFrom_fin_one_iff.mp (hc₀ r₀)⟩,
    fun ⟨c₀, hc₀⟩ ↦ ⟨fun _ ↦ c₀, fun r₀ ↦ weakPushCapturesFrom_fin_one_iff.mpr (hc₀ r₀)⟩⟩

theorem strongPushCopNumber_eq_one_iff [Finite V] [Nonempty V] {D : Digraph V} :
    strongPushCopNumber D = 1 ↔ ∃ c₀ : V, ∀ r₀ : V, OneCopStrongCaptures D c₀ r₀ := by
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  rw [← isStrongPushCopWin_one_iff, ← strongPushCopNumber_le_iff]; omega

theorem weakPushCopNumber_eq_one_iff [Finite V] [Nonempty V] {D : Digraph V} :
    weakPushCopNumber D = 1 ↔ ∃ c₀ : V, ∀ r₀ : V, OneCopWeakCaptures D c₀ r₀ := by
  have h1 : 1 ≤ weakPushCopNumber D := one_le_weakPushCopNumber D
  rw [← isWeakPushCopWin_one_iff, ← weakPushCopNumber_le_iff]; omega

/-- Setup-phase push lemma for 1 cop: if the cop at `c₀` wins against every robber position in
`pushList D L`, then the cop at `c₀` wins in `D` by pushing the vertices of `L` in turn. -/
theorem oneCopStrongCaptures_of_pushList_setup {D : Digraph V} (L : List V) {c₀ : V}
    (hwin : ∀ r : V, OneCopStrongCaptures (pushList D L) c₀ r) (r₀ : V) :
    OneCopStrongCaptures D c₀ r₀ := by
  induction L generalizing D r₀ with
  | nil => exact hwin r₀
  | cons w t ih => exact .push w fun _ r' _ ↦ ih hwin r'

alias OneCopStrongCaptures.of_pushList_setup := oneCopStrongCaptures_of_pushList_setup

private lemma applyCopActions_cons_push {m : ℕ} (D : Digraph V) (w : V) (c₀ : Fin (m + 1) → V) :
    applyCopActions D (Fin.cons (.push w) (fun i ↦ .move (c₀ i.succ))) = pushVertex D w := by
  rw [applyCopActions_def, List.finRange_succ, List.foldl_cons, Fin.cons_zero,
    applyOneCopAction_push, List.foldl_map]
  simp only [Fin.cons_succ]
  generalize List.finRange m = L
  induction L with
  | nil => rfl
  | cons i t ih => simpa only [List.foldl_cons, applyOneCopAction_move] using ih

private lemma nextCopPos_cons_push {m : ℕ} (w : V) (c₀ : Fin (m + 1) → V) :
    nextCopPos c₀ (Fin.cons (.push w) (fun i ↦ .move (c₀ i.succ))) = c₀ := by
  ext j; refine Fin.cases ?_ ?_ j <;> simp [nextCopPos]

private lemma strongPushCapturesFrom_of_pushList_setup {m : ℕ} {D : Digraph V} (L : List V)
    {c₀ : Fin (m + 1) → V} (hwin : ∀ r : V, StrongPushCapturesFrom (pushList D L) c₀ r)
    (r₀ : V) : StrongPushCapturesFrom D c₀ r₀ := by
  induction L generalizing D r₀ with
  | nil => exact hwin r₀
  | cons w t ih =>
    let acts : Fin (m + 1) → CopAction V := Fin.cons (.push w) (fun i ↦ .move (c₀ i.succ))
    refine .step acts (fun j ↦ Fin.cases trivial (fun _ ↦ .inl rfl) j) fun _ r' _ ↦ ?_
    rw [applyCopActions_cons_push, nextCopPos_cons_push]; exact ih hwin r'

private lemma isStrongPushCopWin_of_pushReachable {D D' : Digraph V} (h : IsPushReachable D D')
    {k : ℕ} (hwin : IsStrongPushCopWin D' k) : IsStrongPushCopWin D k := by
  obtain ⟨L, rfl⟩ := h
  cases k with
  | zero =>
    rcases isEmpty_or_nonempty V with hE | hNE
    · exact ⟨Fin.elim0, fun r ↦ isEmptyElim r⟩
    · exact (not_isStrongPushCopWin_zero (pushList D L) hwin).elim
  | succ m => obtain ⟨c₀, hc₀⟩ := hwin; exact ⟨c₀, strongPushCapturesFrom_of_pushList_setup L hc₀⟩

/-- Strong-push `k`-cop winning is invariant under vertex-push reachability. -/
theorem IsPushReachable.isStrongPushCopWin_iff {D D' : Digraph V} (h : IsPushReachable D D')
    (k : ℕ) : IsStrongPushCopWin D k ↔ IsStrongPushCopWin D' k :=
  ⟨isStrongPushCopWin_of_pushReachable h.symm, isStrongPushCopWin_of_pushReachable h⟩

/-- The strong-push cop number $\mathsf{c_{sp}}(\overrightarrow{G})$ is invariant under vertex
pushes. -/
theorem IsPushReachable.strongPushCopNumber_eq [Finite V] {D D' : Digraph V}
    (h : IsPushReachable D D') : strongPushCopNumber D = strongPushCopNumber D' := by
  simp only [strongPushCopNumber_def, h.isStrongPushCopWin_iff]

/-- One cop cannot win on an orientation of a simple graph that is not preconnected, even with
strong push ability. -/
theorem not_isStrongPushCopWin_one_of_not_preconnected {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) (hnp : ¬ G.Preconnected) : ¬ IsStrongPushCopWin D 1 := by
  have hex : ∃ u v : V, ¬ G.Reachable u v := by
    by_contra hall; push Not at hall; exact hnp hall
  obtain ⟨u, v, huv⟩ := hex
  rintro ⟨c₀, hc₀⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : V, ¬ G.Reachable (c₀ 0) r₀ := by
    by_cases hcu : G.Reachable (c₀ 0) u
    · exact ⟨v, fun hcv ↦ huv (hcu.symm.trans hcv)⟩
    · exact ⟨u, hcu⟩
  refine not_strongPushCapturesFrom_of_invariant
    (fun E c r ↦ E.IsOrientationOf G ∧ ¬ G.Reachable (c 0) r) ?_ ⟨hD, hr₀⟩ (hc₀ r₀)
  intro E c r ⟨hE, hnr⟩ acts hleg
  have hc_step : G.Reachable (c 0) (nextCopPos c acts 0) := by
    have h0 := hleg 0
    cases ha : acts 0 with
    | move u' =>
      rw [ha, CopAction.isStrongLegal_move] at h0
      simp only [nextCopPos_apply, ha, CopAction.nextPos_move]
      exact h0.elim (fun heq ↦ heq ▸ .refl _) fun hadj ↦ (hE.adj_of_adj hadj).reachable
    | push w => simp [nextCopPos_apply, ha]
  have hnr' : ¬ G.Reachable (nextCopPos c acts 0) r := fun hcr ↦ hnr (hc_step.trans hcr)
  have hr_not : r ∉ Set.range (nextCopPos c acts) := by
    rw [mem_range_fin_one_iff]; exact fun heq ↦ hnr' (heq ▸ .refl _)
  exact ⟨hr_not, r, .inl rfl, isOrientationOf_applyCopActions_iff.mpr hE, hnr'⟩

/-- On a finite simple graph that is not preconnected, every orientation has strong-push cop
number strictly greater than `1`. -/
theorem one_lt_strongPushCopNumber_of_not_preconnected [Finite V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) (hnp : ¬ G.Preconnected) :
    1 < strongPushCopNumber D := by
  have hne : Nonempty V := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hnp fun u ↦ isEmptyElim u
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hnot1 : strongPushCopNumber D ≠ 1 := fun heq ↦
    not_isStrongPushCopWin_one_of_not_preconnected hD hnp (strongPushCopNumber_le_iff.mp heq.le)
  omega

end PushGames

/-! ### 4. Capturing Trapped and Low-Out-Degree Robbers and Forced-Move Combinators -/

section TrapAndForcedMoves
variable {V : Type*} {D : Digraph V}

private lemma eq_of_isTrapped_step {v r' : V} (htrap : IsTrapped D v)
    (hr' : r' = v ∨ D.Adj v r') : r' = v :=
  hr'.elim id fun hadj ↦ (isTrapped_iff_forall_not_adj.mp htrap r' hadj).elim

/-- On an orientation `D` of a connected simple graph `G`, a single cop with weak push ability
captures a robber trapped at `v` from any starting vertex `c`. -/
theorem oneCopWeakCaptures_of_isTrapped {G : SimpleGraph V} (hconn : G.Connected)
    (hD : D.IsOrientationOf G) {v : V} (htrap : IsTrapped D v) (c : V) :
    OneCopWeakCaptures D c v := by
  suffices ∀ (d : ℕ) {E : Digraph V}, E.IsOrientationOf G → IsTrapped E v →
      ∀ c : V, G.dist c v = d → OneCopWeakCaptures E c v from
    this (G.dist c v) hD htrap c rfl
  intro d
  induction d with
  | zero => intro E _ _ c hd; exact .of_eq (hconn.dist_eq_zero_iff.mp hd).symm
  | succ m ih =>
    intro E hE htrapE c hd
    cases m with
    | zero =>
      have hadjG : G.Adj c v := G.dist_eq_one_iff_adj.mp hd
      have hnot_vc : ¬ E.Adj v c := isTrapped_iff_forall_not_adj.mp htrapE c
      exact .of_adj ((hE.adj_or_adj_of_adj hadjG).resolve_right hnot_vc)
    | succ k =>
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist c v
      rw [hd] at hp
      cases p with
      | nil => cases hp
      | @cons _ u _ hcu q =>
        simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
        have hdu_le : G.dist u v ≤ k + 1 := hp ▸ G.dist_le q
        have htri : G.dist c v ≤ G.dist c u + G.dist u v := hconn.dist_triangle
        have hdcu1 : G.dist c u = 1 := G.dist_eq_one_iff_adj.mpr hcu
        have hdu : G.dist u v = k + 1 := by omega
        have hne_cv : c ≠ v := fun heq ↦ by subst heq; simp at hd
        have hnadj_vc : ¬ G.Adj v c := fun hvc ↦ by
          have hd1 : G.dist c v = 1 := G.dist_eq_one_iff_adj.mpr hvc.symm; omega
        by_cases hecu : E.Adj c u
        · refine .move u (.inr hecu) fun _ r' hr' ↦ ?_
          rw [eq_of_isTrapped_step htrapE hr']; exact ih hE htrapE u hdu
        · have heuc : E.Adj u c := (hE.adj_or_adj_of_adj hcu).resolve_left hecu
          have hE' : (pushVertex E c).IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hE
          have htrap' : IsTrapped (pushVertex E c) v := by
            rw [isTrapped_def,
              IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hE hne_cv hnadj_vc]
            exact htrapE
          have he'cu : (pushVertex E c).Adj c u :=
            (pushVertex_adj_self_left hcu.ne.symm).mpr heuc
          refine .push fun _ r₁ hr₁ ↦ ?_
          rw [eq_of_isTrapped_step htrap' hr₁]
          refine .move u (.inr he'cu) fun _ r₂ hr₂ ↦ ?_
          rw [eq_of_isTrapped_step htrap' hr₂]; exact ih hE' htrap' u hdu

/-- On an orientation `D` of a connected simple graph `G`, a single cop with strong push ability
captures a robber trapped at `v` from any starting vertex `c`. -/
theorem oneCopStrongCaptures_of_isTrapped {G : SimpleGraph V} (hconn : G.Connected)
    (hD : D.IsOrientationOf G) {v : V} (htrap : IsTrapped D v) (c : V) :
    OneCopStrongCaptures D c v :=
  (oneCopWeakCaptures_of_isTrapped hconn hD htrap c).toStrong

/-- If `D.outDegree u = 1`, then `D.outNeighborSet u` is a singleton `{a}`. -/
theorem exists_eq_singleton_of_outDegree_eq_one [Fintype V] {D : Digraph V} {u : V}
    (h : D.outDegree u = 1) : ∃ a : V, D.outNeighborSet u = {a} := by
  rw [Digraph.outDegree_eq_ncard] at h; exact Set.ncard_eq_one.mp h

/-- If `D.outDegree u = 2`, then `D.outNeighborSet u` consists of two distinct vertices
`{a, b}`. -/
theorem exists_eq_pair_of_outDegree_eq_two [Fintype V] {D : Digraph V} {u : V}
    (h : D.outDegree u = 2) : ∃ a b : V, a ≠ b ∧ D.outNeighborSet u = {a, b} := by
  rw [Digraph.outDegree_eq_ncard] at h; exact Set.ncard_eq_two.mp h

/-- If `v` has out-degree at most `1` in a finite oriented digraph `D`, then a cop at `c` has a
strong-legal action that traps `v` immediately. -/
theorem exists_strongLegal_isTrapped_of_outDegree_le_one [Fintype V] (hD : D.IsOriented)
    {v : V} (hdeg : D.outDegree v ≤ 1) (c : V) :
    ∃ act : CopAction V, act.IsStrongLegal D c ∧ IsTrapped (applyOneCopAction D act) v := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · exact ⟨.move c, .inl rfl, isTrapped_iff_outDegree_eq_zero.mpr h0⟩
  · obtain ⟨u, hu⟩ := exists_eq_singleton_of_outDegree_eq_one h1
    have hvu : u ∈ D.outNeighborSet v := hu ▸ Set.mem_singleton u
    refine ⟨.push u, trivial, ?_⟩
    rw [applyOneCopAction_push, isTrapped_def, outNeighborSet_pushVertex_of_adj hD hvu, hu,
      Set.sdiff_self]

/-- On an orientation `D` of a finite connected simple graph `G`, if the robber occupies a vertex
`v` with `D.outDegree v ≤ 1` on the cop's turn, then one strong-push cop captures the robber. -/
theorem oneCopStrongCaptures_of_outDegree_le_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hD : D.IsOrientationOf G) {v : V} (hdeg : D.outDegree v ≤ 1)
    (c : V) : OneCopStrongCaptures D c v := by
  obtain ⟨act, _, htrap⟩ := exists_strongLegal_isTrapped_of_outDegree_le_one hD.isOriented hdeg c
  cases act with
  | move _ => exact oneCopStrongCaptures_of_isTrapped hconn hD htrap c
  | push w =>
    refine .push w fun _ r' hr' ↦ ?_
    rw [eq_of_isTrapped_step htrap hr']
    exact oneCopStrongCaptures_of_isTrapped hconn (isOrientationOf_pushVertex_iff.mpr hD) htrap c

/-- If `D.outNeighborSet v = {u}`, pushing `u` traps `v` and one strong-push cop captures `v` on
any connected underlying graph `G`. -/
theorem oneCopStrongCaptures_of_outNeighborSet_eq_singleton {G : SimpleGraph V}
    (hconn : G.Connected) (hD : D.IsOrientationOf G) {v u : V}
    (hout : D.outNeighborSet v = {u}) (c : V) : OneCopStrongCaptures D c v := by
  have hvu : u ∈ D.outNeighborSet v := hout ▸ Set.mem_singleton u
  have htrap : IsTrapped (pushVertex D u) v := by
    rw [isTrapped_def, outNeighborSet_pushVertex_of_adj hD.isOriented hvu, hout, Set.sdiff_self]
  refine .push u fun _ r' hr' ↦ ?_
  rw [eq_of_isTrapped_step htrap hr']
  exact oneCopStrongCaptures_of_isTrapped hconn (isOrientationOf_pushVertex_iff.mpr hD) htrap c

/-- Forced robber-move combinator from a singleton out-neighborhood `D.outNeighborSet u = {a}`. -/
theorem oneCopStrongCaptures_robberStep_of_outNeighborSet_eq_singleton {G : SimpleGraph V}
    (hconn : G.Connected) (hD : D.IsOrientationOf G) {u a c r' : V}
    (hout : D.outNeighborSet u = {a}) (hwin : OneCopStrongCaptures D c a)
    (hr' : r' = u ∨ D.Adj u r') : OneCopStrongCaptures D c r' := by
  rcases hr' with rfl | hadj
  · exact oneCopStrongCaptures_of_outNeighborSet_eq_singleton hconn hD hout c
  · have hr'_mem : r' ∈ D.outNeighborSet u := hadj
    rw [hout, Set.mem_singleton_iff] at hr'_mem
    exact hr'_mem ▸ hwin

/-- Forced-move combinator for out-degree `2`: when `D.outNeighborSet u = {a, b}` with `a ≠ b`,
pushing `a` leaves `b` as the unique out-neighbor of `u`, so winning from `(pushVertex D a, c, b)`
implies winning from `(D, c, u)`. -/
theorem oneCopStrongCaptures_of_push_outNeighbor_pair {G : SimpleGraph V}
    (hconn : G.Connected) (hD : D.IsOrientationOf G) {u a b c : V}
    (hout : D.outNeighborSet u = {a, b}) (hab : a ≠ b)
    (hwin : OneCopStrongCaptures (pushVertex D a) c b) : OneCopStrongCaptures D c u := by
  have hua : a ∈ D.outNeighborSet u := hout ▸ Set.mem_insert a {b}
  have hout' : (pushVertex D a).outNeighborSet u = {b} := by
    rw [outNeighborSet_pushVertex_of_adj hD.isOriented hua, hout]
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hna⟩ ↦ hx.resolve_left hna, fun hxb ↦ ⟨.inr hxb, hxb ▸ hab.symm⟩⟩
  exact .push a fun _ r' hr' ↦
    oneCopStrongCaptures_robberStep_of_outNeighborSet_eq_singleton hconn
      (isOrientationOf_pushVertex_iff.mpr hD) hout' hwin hr'

/-- Forced-move combinator for in-degree `1`: when `D.inNeighborSet u = {a}`, pushing `u` makes
`a` the unique out-neighbor of `u`, so winning from `(pushVertex D u, c, a)` implies winning from
`(D, c, u)`. -/
theorem oneCopStrongCaptures_of_push_self_inNeighbor_singleton {G : SimpleGraph V}
    (hconn : G.Connected) (hD : D.IsOrientationOf G) {u a c : V}
    (hin : D.inNeighborSet u = {a})
    (hwin : OneCopStrongCaptures (pushVertex D u) c a) : OneCopStrongCaptures D c u := by
  have hout' : (pushVertex D u).outNeighborSet u = {a} := by
    rw [outNeighborSet_pushVertex_self hD.isLoopless u, hin]
  exact .push u fun _ r' hr' ↦
    oneCopStrongCaptures_robberStep_of_outNeighborSet_eq_singleton hconn
      (isOrientationOf_pushVertex_iff.mpr hD) hout' hwin hr'

end TrapAndForcedMoves

end Papers.arxiv_2505_21450
