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

public import Papers.arxiv_2505_21450.PushGame

/-!
# Graphs Pushable to Directed Acyclic Graphs

This module formalizes the structure and pursuit-evasion theory of oriented graphs that can be
transformed into directed acyclic graphs (DAGs) via vertex pushes, as developed in Harmender
Gahlawat, *Pushing Cops and Robber on Graphs of Maximum Degree 4* (`arXiv:2505.21450v2`), proved in
standard Lean axioms:

1. **Orientations pushable to DAGs (`IsPushableToDAG`)**:
   definition, list-push characterization (`isPushableToDAG_iff_exists_pushList`), inclusion of
   acyclic digraphs (`IsAcyclic.isPushableToDAG`), and invariance under `IsPushReachable`,
   `pushVertex`, `pushList`, and finite `pushSet`.
2. **Source-reachability expansion step**:
   given an acyclic orientation `D` of a preconnected simple graph `G` and a source vertex `u` of
   `D` whose unreachable complement `Y = {x | Relation.ReflTransGen D.Adj u x}ᶜ` is nonempty,
   pushing `Y` via `pushSet` (on arbitrary vertex types, `pushSet_compl_reflTransGen_step`) or via
   `pushList` (on finite vertex types, `exists_pushList_compl_reflTransGen_step`) preserves
   acyclicity, keeps `u` a source, preserves directed reachability from `u` to every previously
   reachable vertex, and makes at least one vertex of `Y` reachable from `u`.
3. **Reduction of DAGs to single-source DAGs**:
   equivalence between possessing a unique source and quasi-strong connectivity on finite DAGs
   (`existsUnique_isSource_iff_isQuasiStronglyConnected`), and iterative push reduction of any
   acyclic orientation of a finite connected simple graph to an acyclic orientation with a unique
   source (`exists_isPushReachable_isAcyclic_unique_source`,
   `exists_isPushReachable_isAcyclic_forall_reflTransGen`).
4. **Classical and strong-push 1-cop winning on DAGs and pushable-to-DAG graphs**:
   classical push-free 1-cop capture on finite DAGs from any cop position reaching the robber
   (`classicalCapturesFrom_of_isAcyclic_reflTransGen`), classical and weak/strong-push cop number
   `1` for finite single-source DAGs (`copNumber_eq_one_of_isAcyclic_unique_isSource`,
   `strongPushCopNumber_eq_one_of_isAcyclic_unique_isSource`), and strong-push cop number `1` for
   every orientation of a finite connected simple graph that is pushable to a DAG
   (`isStrongPushCopWin_one_of_isPushableToDAG`,
   `strongPushCopNumber_eq_one_of_isPushableToDAG`).
5. **Intended-domain separation witness on `Fin 4`**:
   an explicit non-acyclic orientation `cyclicDiamondDigraph` of the connected, non-complete
   4-vertex diamond graph `diamondGraphFinFour` that is pushable to a DAG and satisfies
   `strongPushCopNumber cyclicDiamondDigraph = 1` whereas `copNumber cyclicDiamondDigraph = 2`
   (`cyclicDiamondDigraph_benchmark`).

## Main declarations

- `Papers.«arxiv-2505.21450».IsPushableToDAG`,
  `Papers.«arxiv-2505.21450».isPushableToDAG_iff_exists_pushList`,
  `Papers.«arxiv-2505.21450».IsAcyclic.isPushableToDAG`,
  `Papers.«arxiv-2505.21450».IsPushReachable.isPushableToDAG_iff`
- `Papers.«arxiv-2505.21450».pushSet_compl_reflTransGen_step`,
  `Papers.«arxiv-2505.21450».exists_pushList_compl_reflTransGen_step`
- `Papers.«arxiv-2505.21450».existsUnique_isSource_iff_isQuasiStronglyConnected`,
  `Papers.«arxiv-2505.21450».exists_isPushReachable_isAcyclic_forall_reflTransGen`,
  `Papers.«arxiv-2505.21450».exists_isPushReachable_isAcyclic_unique_source`
- `Papers.«arxiv-2505.21450».classicalCapturesFrom_of_isAcyclic_reflTransGen`,
  `Papers.«arxiv-2505.21450».isCopWin_one_of_isAcyclic_unique_isSource`,
  `Papers.«arxiv-2505.21450».copNumber_eq_one_of_isAcyclic_unique_isSource`
- `Papers.«arxiv-2505.21450».isStrongPushCopWin_one_of_isPushableToDAG`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_isPushableToDAG`
- `Papers.«arxiv-2505.21450».diamondGraphFinFour`,
  `Papers.«arxiv-2505.21450».cyclicDiamondDigraph`,
  `Papers.«arxiv-2505.21450».cyclicDiamondDigraph_benchmark`

## Source correspondence

- `main.tex`:
  - Lemma 3.1 (lines 321–332): `pushSet_compl_reflTransGen_step` and
    `exists_pushList_compl_reflTransGen_step`.
  - Lemma 3.2 (lines 335–340): `exists_isPushReachable_isAcyclic_of_isSource`,
    `exists_isPushReachable_isAcyclic_forall_reflTransGen`, and
    `exists_isPushReachable_isAcyclic_unique_source`.
  - Theorem 1.1 (lines 219–223 and 343–346):
    `classicalCapturesFrom_of_isAcyclic_reflTransGen`,
    `isCopWin_one_of_isAcyclic_unique_isSource`,
    `isStrongPushCopWin_one_of_isPushableToDAG`, and
    `strongPushCopNumber_eq_one_of_isPushableToDAG`.
-/

public section

namespace Papers.arxiv_2505_21450

/-! ### 1. Digraphs Pushable to Directed Acyclic Graphs -/

section PushableToDAG
variable {V : Type*}

/-- A digraph `D` is pushable to a DAG if some finite sequence of vertex pushes transforms `D` into
an acyclic digraph `D'`. -/
@[expose, nolint defsWithUnderscore] def IsPushableToDAG (D : Digraph V) : Prop :=
  ∃ D' : Digraph V, IsPushReachable D D' ∧ D'.IsAcyclic

lemma isPushableToDAG_def (D : Digraph V) :
    IsPushableToDAG D = ∃ D' : Digraph V, IsPushReachable D D' ∧ D'.IsAcyclic := rfl

@[simp, grind =] theorem isPushableToDAG_iff {D : Digraph V} :
    IsPushableToDAG D ↔ ∃ D' : Digraph V, IsPushReachable D D' ∧ D'.IsAcyclic := .rfl

/-- `D` is pushable to a DAG if and only if `(pushList D L).IsAcyclic` for some list `L : List V`.
-/
theorem isPushableToDAG_iff_exists_pushList {D : Digraph V} :
    IsPushableToDAG D ↔ ∃ L : List V, (pushList D L).IsAcyclic := by
  rw [isPushableToDAG_iff]
  exact ⟨fun ⟨_, ⟨L, rfl⟩, h⟩ ↦ ⟨L, h⟩, fun ⟨L, h⟩ ↦ ⟨pushList D L, ⟨L, rfl⟩, h⟩⟩

/-- Every acyclic digraph is pushable to a DAG via the empty push sequence. -/
theorem IsAcyclic.isPushableToDAG {D : Digraph V} (h : D.IsAcyclic) : IsPushableToDAG D :=
  ⟨D, .refl D, h⟩

/-- Being pushable to a DAG is invariant under vertex-push reachability. -/
theorem IsPushReachable.isPushableToDAG_iff {D₁ D₂ : Digraph V} (h : IsPushReachable D₁ D₂) :
    IsPushableToDAG D₁ ↔ IsPushableToDAG D₂ :=
  ⟨fun ⟨D', h₁, hacyc⟩ ↦ ⟨D', h.symm.trans h₁, hacyc⟩,
    fun ⟨D', h₂, hacyc⟩ ↦ ⟨D', h.trans h₂, hacyc⟩⟩

/-- Pushing a single vertex preserves and reflects `IsPushableToDAG`. -/
theorem isPushableToDAG_pushVertex_iff (D : Digraph V) (v : V) :
    IsPushableToDAG (pushVertex D v) ↔ IsPushableToDAG D :=
  (IsPushReachable.of_pushVertex D v).symm.isPushableToDAG_iff

/-- Pushing any list of vertices preserves and reflects `IsPushableToDAG`. -/
theorem isPushableToDAG_pushList_iff (D : Digraph V) (L : List V) :
    IsPushableToDAG (pushList D L) ↔ IsPushableToDAG D :=
  (isPushReachable_iff.mpr ⟨L, rfl⟩ : IsPushReachable D (pushList D L)).symm.isPushableToDAG_iff

/-- Pushing any finite vertex subset preserves and reflects `IsPushableToDAG`. -/
theorem isPushableToDAG_pushSet_iff {S : Set V} (hS : S.Finite) (D : Digraph V) :
    IsPushableToDAG (pushSet D S) ↔ IsPushableToDAG D :=
  (IsPushReachable.of_pushSet hS D).symm.isPushableToDAG_iff

end PushableToDAG

/-! ### 2. Expanding Source Reachability by Pushing Unreachable Vertices -/

section ExpandReachability
variable {V : Type*}

private lemma xor_iff_or {P Q : Prop} : Xor P Q ↔ (P ∧ ¬ Q) ∨ (Q ∧ ¬ P) := .rfl

private lemma not_adj_of_reflTransGen_notMem {D : Digraph V} {u x y : V}
    (hx : Relation.ReflTransGen D.Adj u x) (hy : ¬ Relation.ReflTransGen D.Adj u y) :
    ¬ D.Adj x y :=
  fun hxy ↦ hy (hx.tail hxy)

private lemma adj_pushSet_compl_of_mem {D : Digraph V} {u a b : V}
    (ha : a ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V))
    (hab : (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).Adj a b) :
    b ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) ∧ D.Adj a b := by
  rw [pushSet_adj] at hab
  by_cases hb : b ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V)
  · simp only [ha, hb, xor_self, false_and, not_false_eq_true, true_and, false_or] at hab
    exact ⟨hb, hab⟩
  · have hbx : Relation.ReflTransGen D.Adj u b := Set.notMem_compl_iff.mp hb
    have hay : ¬ Relation.ReflTransGen D.Adj u a := ha
    simp only [xor_iff_or, ha, hb, not_false_eq_true, and_self, true_and,
      not_true_eq_false, false_and, or_false] at hab
    exact (not_adj_of_reflTransGen_notMem hbx hay hab).elim

private lemma adj_pushSet_compl_of_notMem {D : Digraph V} {u a b : V}
    (hb : b ∉ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V))
    (hab : (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).Adj a b) :
    a ∉ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) ∧ D.Adj a b := by
  have ha : a ∉ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) :=
    fun ha_in ↦ hb (adj_pushSet_compl_of_mem ha_in hab).1
  rw [pushSet_adj] at hab
  simp only [ha, hb, xor_self, false_and, not_false_eq_true, true_and, false_or] at hab
  exact ⟨ha, hab⟩

private lemma transGen_pushSet_compl_of_mem {D : Digraph V} {u a b : V}
    (hab : Relation.TransGen (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).Adj a b)
    (ha : a ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V)) :
    b ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) ∧ Relation.TransGen D.Adj a b := by
  induction hab with
  | single h => exact ⟨(adj_pushSet_compl_of_mem ha h).1, .single (adj_pushSet_compl_of_mem ha h).2⟩
  | tail _ hcb ih =>
    exact ⟨(adj_pushSet_compl_of_mem ih.1 hcb).1, ih.2.tail (adj_pushSet_compl_of_mem ih.1 hcb).2⟩

private lemma transGen_pushSet_compl_of_notMem {D : Digraph V} {u a b : V}
    (hab : Relation.TransGen (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).Adj a b)
    (hb : b ∉ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V)) :
    a ∉ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) ∧ Relation.TransGen D.Adj a b := by
  induction hab with
  | single h =>
    exact ⟨(adj_pushSet_compl_of_notMem hb h).1, .single (adj_pushSet_compl_of_notMem hb h).2⟩
  | tail _ hcb ih =>
    obtain ⟨hc, hdcb⟩ := adj_pushSet_compl_of_notMem hb hcb
    exact ⟨(ih hc).1, (ih hc).2.tail hdcb⟩

/-- Pushing the set of vertices not reachable from `u` preserves acyclicity of `D`. -/
theorem isAcyclic_pushSet_compl_reflTransGen {D : Digraph V} (hacyc : D.IsAcyclic) (u : V) :
    (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hvv
  by_cases hv : v ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V)
  · exact hacyc.not_transGen_self v (transGen_pushSet_compl_of_mem hvv hv).2
  · exact hacyc.not_transGen_self v (transGen_pushSet_compl_of_notMem hvv hv).2

/-- If `u` is a source in `D`, then `u` remains a source after pushing the set of vertices not
reachable from `u`. -/
theorem isSource_pushSet_compl_reflTransGen {D : Digraph V} {u : V} (hu : D.IsSource u) :
    (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).IsSource u := by
  rw [Digraph.isSource_iff]
  intro w hwu
  have hu_notMem : u ∉ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) :=
    Set.notMem_compl_iff.mpr .refl
  exact hu.not_adj w (adj_pushSet_compl_of_notMem hu_notMem hwu).2

/-- Every vertex reachable from `u` in `D` remains reachable from `u` after pushing the set of
vertices not reachable from `u`. -/
theorem reflTransGen_pushSet_compl_of_reflTransGen {D : Digraph V} {u x : V}
    (hx : Relation.ReflTransGen D.Adj u x) :
    Relation.ReflTransGen (pushSet D ({z : V | Relation.ReflTransGen D.Adj u z}ᶜ)).Adj u x := by
  induction hx with
  | refl => exact .refl
  | @tail w z hwz hdz ih =>
    have hw_not : w ∉ ({v : V | Relation.ReflTransGen D.Adj u v}ᶜ : Set V) :=
      Set.notMem_compl_iff.mpr hwz
    have hz_not : z ∉ ({v : V | Relation.ReflTransGen D.Adj u v}ᶜ : Set V) :=
      Set.notMem_compl_iff.mpr (hwz.tail hdz)
    have hpush_wz : (pushSet D ({v : V | Relation.ReflTransGen D.Adj u v}ᶜ)).Adj w z := by
      rw [pushSet_adj]; exact .inr ⟨by simp [hw_not, hz_not], hdz⟩
    exact ih.tail hpush_wz

/-- On an orientation `D` of a preconnected simple graph `G`, if the complement
`{x | Relation.ReflTransGen D.Adj u x}ᶜ` is nonempty, pushing that complement makes at least one
previously unreachable vertex reachable from `u`. -/
theorem exists_notMem_reflTransGen_pushSet_compl {G : SimpleGraph V} (hconn : G.Preconnected)
    {D : Digraph V} (hD : D.IsOrientationOf G) {u : V}
    (hY : ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V).Nonempty) :
    ∃ y ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V),
      Relation.ReflTransGen (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).Adj u y := by
  let X : Set V := {x : V | Relation.ReflTransGen D.Adj u x}
  have hX_ne : X.Nonempty := ⟨u, .refl⟩
  have hX_univ : X ≠ Set.univ := fun heq ↦ by
    obtain ⟨y, hy⟩ := hY
    have hyX : y ∈ X := heq ▸ Set.mem_univ y
    exact hy hyX
  have hpreD : D.toSimpleGraphInclusive.Preconnected := hD.toSimpleGraphInclusive_eq.symm ▸ hconn
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀ | hy₀x₀⟩ :=
    Digraph.exists_adj_mem_notMem_of_preconnected hpreD hX_ne hX_univ
  · exact (not_adj_of_reflTransGen_notMem hx₀ hy₀ hxy₀).elim
  · have hx₀_not : x₀ ∉ Xᶜ := Set.notMem_compl_iff.mpr hx₀
    have hy₀_mem : y₀ ∈ Xᶜ := hy₀
    have hadj' : (pushSet D Xᶜ).Adj x₀ y₀ := by
      rw [pushSet_adj]; exact .inl ⟨by simp [xor_iff_or, hx₀_not, hy₀_mem], hy₀x₀⟩
    exact ⟨y₀, hy₀_mem, (reflTransGen_pushSet_compl_of_reflTransGen hx₀).tail hadj'⟩

/-- Set-push expansion step on arbitrary vertex types: given an acyclic orientation `D` of a
preconnected simple graph `G` and a source `u` of `D` whose unreachable set
`Y = {x | Relation.ReflTransGen D.Adj u x}ᶜ` is nonempty, `pushSet D Y` remains acyclic with source
`u`, preserves reachability from `u` on `{x | Relation.ReflTransGen D.Adj u x}`, and reaches at
least one vertex of `Y`. -/
theorem pushSet_compl_reflTransGen_step {G : SimpleGraph V} (hconn : G.Preconnected)
    {D : Digraph V} (hD : D.IsOrientationOf G) (hacyc : D.IsAcyclic) {u : V} (hu : D.IsSource u)
    (hY : ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V).Nonempty) :
    ((pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).IsAcyclic ∧
      (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).IsSource u) ∧
    (∀ x ∈ {x : V | Relation.ReflTransGen D.Adj u x},
      Relation.ReflTransGen (pushSet D ({z : V | Relation.ReflTransGen D.Adj u z}ᶜ)).Adj u x) ∧
    ∃ y ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V),
      Relation.ReflTransGen (pushSet D ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)).Adj u y :=
  ⟨⟨isAcyclic_pushSet_compl_reflTransGen hacyc u, isSource_pushSet_compl_reflTransGen hu⟩,
    fun _ hx ↦ reflTransGen_pushSet_compl_of_reflTransGen hx,
    exists_notMem_reflTransGen_pushSet_compl hconn hD hY⟩

/-- List-push expansion step on finite vertex types: given an acyclic orientation `D` of a
preconnected simple graph `G` and a source `u` of `D` whose unreachable set
`Y = {x | Relation.ReflTransGen D.Adj u x}ᶜ` is nonempty, there exists a list `L` of vertices in `Y`
such that `pushList D L` is acyclic with source `u`, preserves reachability from `u` to all
previously reachable vertices, and reaches at least one vertex of `Y`. -/
theorem exists_pushList_compl_reflTransGen_step [Finite V] {G : SimpleGraph V}
    (hconn : G.Preconnected) {D : Digraph V} (hD : D.IsOrientationOf G) (hacyc : D.IsAcyclic)
    {u : V} (hu : D.IsSource u)
    (hY : ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V).Nonempty) :
    ∃ L : List V,
      (∀ y ∈ L, y ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V)) ∧
      ((pushList D L).IsAcyclic ∧ (pushList D L).IsSource u) ∧
      (∀ x ∈ {x : V | Relation.ReflTransGen D.Adj u x},
        Relation.ReflTransGen (pushList D L).Adj u x) ∧
      ∃ y ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V),
        Relation.ReflTransGen (pushList D L).Adj u y := by
  obtain ⟨L, hLmem, hLeq⟩ :=
    exists_pushList_eq_pushSet (Set.toFinite ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ)) D
  refine ⟨L, hLmem, ?_⟩
  rw [hLeq]
  exact pushSet_compl_reflTransGen_step hconn hD hacyc hu hY

end ExpandReachability

/-! ### 3. Pushing Finite Connected DAGs to Single-Source DAGs -/

section SingleSourceDAG
variable {V : Type*}

/-- In any acyclic digraph `D`, a vertex `u` that reaches every vertex of `D` is the unique source
of `D`. -/
theorem isSource_and_unique_of_forall_reflTransGen {D : Digraph V} (hacyc : D.IsAcyclic) {u : V}
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj u v) :
    D.IsSource u ∧ ∀ s : V, D.IsSource s → s = u :=
  ⟨Digraph.isSource_iff.mpr fun x hxu ↦
      hacyc.not_transGen_self u (Relation.TransGen.tail' (hreach x) hxu),
    fun _ hs ↦ (hs.eq_of_reflTransGen (hreach _)).symm⟩

/-- In a finite acyclic digraph `D`, if `u` is the unique source of `D`, then `u` reaches every
vertex of `D` along a directed walk. -/
theorem forall_reflTransGen_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {u : V} (huniq : ∀ s : V, D.IsSource s → s = u) (v : V) :
    Relation.ReflTransGen D.Adj u v := by
  let A : Set V := {w : V | Relation.ReflTransGen D.Adj w v}
  have : Nonempty A := ⟨⟨v, .refl⟩⟩
  obtain ⟨⟨s, hsA⟩, hs_ind⟩ := (hacyc.induce A).exists_isSource
  have hs_src : D.IsSource s := Digraph.isSource_iff.mpr fun x hxs ↦
    hs_ind.not_adj ⟨x, .head hxs hsA⟩ (Digraph.induce_adj.mpr hxs)
  exact huniq s hs_src ▸ hsA

/-- A finite acyclic digraph has a unique source if and only if it is quasi-strongly connected
(some root vertex reaches every vertex). -/
theorem existsUnique_isSource_iff_isQuasiStronglyConnected [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) : (∃! u : V, D.IsSource u) ↔ D.IsQuasiStronglyConnected := by
  rw [Digraph.isQuasiStronglyConnected_iff]
  constructor
  · rintro ⟨u, -, huniq⟩; exact ⟨u, forall_reflTransGen_of_isAcyclic_unique_isSource hacyc huniq⟩
  · rintro ⟨u, hreach⟩
    obtain ⟨hu, huniq⟩ := isSource_and_unique_of_forall_reflTransGen hacyc hreach
    exact ⟨u, hu, huniq⟩

private lemma forall_reflTransGen_of_compl_eq_empty {D : Digraph V} {u : V}
    (hemp : ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) = ∅) (v : V) :
    Relation.ReflTransGen D.Adj u v := by
  by_contra hnv
  have hmem : v ∈ ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V) := hnv
  rw [hemp] at hmem; exact hmem

/-- Given an acyclic orientation `D` of a finite preconnected simple graph `G` and a chosen source
`u` of `D`, some sequence of vertex pushes transforms `D` into an acyclic orientation `D'` in which
`u` remains a source and reaches every vertex (hence is the unique source of `D'`). -/
theorem exists_isPushReachable_isAcyclic_of_isSource [Finite V] {G : SimpleGraph V}
    (hconn : G.Preconnected) {D : Digraph V} (hD : D.IsOrientationOf G) (hacyc : D.IsAcyclic)
    {u : V} (hu : D.IsSource u) :
    ∃ D' : Digraph V, IsPushReachable D D' ∧ D'.IsAcyclic ∧ D'.IsSource u ∧
      (∀ v : V, Relation.ReflTransGen D'.Adj u v) ∧ ∀ s : V, D'.IsSource s → s = u := by
  suffices ∀ (n : ℕ) {E : Digraph V}, E.IsOrientationOf G → E.IsAcyclic → E.IsSource u →
      ({x : V | Relation.ReflTransGen E.Adj u x}ᶜ : Set V).ncard ≤ n →
      ∃ D' : Digraph V, IsPushReachable E D' ∧ D'.IsAcyclic ∧ D'.IsSource u ∧
        (∀ v : V, Relation.ReflTransGen D'.Adj u v) ∧ ∀ s : V, D'.IsSource s → s = u from
    this ({x : V | Relation.ReflTransGen D.Adj u x}ᶜ : Set V).ncard hD hacyc hu le_rfl
  intro n
  induction n with
  | zero =>
    intro E _ hacycE huE hcard
    have hreach := forall_reflTransGen_of_compl_eq_empty
      ((Set.ncard_eq_zero (s := {x : V | Relation.ReflTransGen E.Adj u x}ᶜ)).mp
        (Nat.le_zero.mp hcard))
    exact ⟨E, .refl E, hacycE, huE, hreach,
      (isSource_and_unique_of_forall_reflTransGen hacycE hreach).2⟩
  | succ m ih =>
    intro E hE hacycE huE hcard
    rcases Set.eq_empty_or_nonempty ({x : V | Relation.ReflTransGen E.Adj u x}ᶜ : Set V) with
      hemp | hne
    · have hreach := forall_reflTransGen_of_compl_eq_empty hemp
      exact ⟨E, .refl E, hacycE, huE, hreach,
        (isSource_and_unique_of_forall_reflTransGen hacycE hreach).2⟩
    · obtain ⟨L, _, ⟨hacyc₁, hu₁⟩, hsubX, y₀, hy₀_mem, hy₀_reach⟩ :=
        exists_pushList_compl_reflTransGen_step hconn hE hacycE huE hne
      set E₁ := pushList E L
      have hE₁ : E₁.IsOrientationOf G := (isOrientationOf_pushList_iff L).mpr hE
      have hssub : ({x : V | Relation.ReflTransGen E₁.Adj u x}ᶜ : Set V) ⊂
          ({x : V | Relation.ReflTransGen E.Adj u x}ᶜ : Set V) := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun z hz hzu ↦ hz (hsubX z hzu), fun heq ↦ ?_⟩
        have hy₀_not : y₀ ∉ ({x : V | Relation.ReflTransGen E₁.Adj u x}ᶜ : Set V) :=
          Set.notMem_compl_iff.mpr hy₀_reach
        exact hy₀_not (heq ▸ hy₀_mem)
      have hlt : ({x : V | Relation.ReflTransGen E₁.Adj u x}ᶜ : Set V).ncard <
          ({x : V | Relation.ReflTransGen E.Adj u x}ᶜ : Set V).ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      obtain ⟨D', hpush', hacyc', hu', hreach', huniq'⟩ :=
        ih hE₁ hacyc₁ hu₁ (by omega)
      exact ⟨D', (isPushReachable_iff.mpr ⟨L, rfl⟩).trans hpush', hacyc', hu', hreach', huniq'⟩

/-- Every acyclic orientation `D` of a finite connected simple graph `G` can be pushed to an acyclic
orientation `D'` possessing a unique source `u` that reaches every vertex of `D'`. -/
theorem exists_isPushReachable_isAcyclic_forall_reflTransGen [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G) (hacyc : D.IsAcyclic) :
    ∃ (D' : Digraph V) (u : V), IsPushReachable D D' ∧ D'.IsAcyclic ∧
      (∀ v : V, Relation.ReflTransGen D'.Adj u v) ∧ ∃! s : V, D'.IsSource s := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := hacyc.exists_isSource
  obtain ⟨D', hpush, hacyc', hu', hreach, huniq⟩ :=
    exists_isPushReachable_isAcyclic_of_isSource hconn.preconnected hD hacyc hu
  exact ⟨D', u, hpush, hacyc', hreach, u, hu', huniq⟩

/-- Every acyclic orientation `D` of a finite connected simple graph `G` can be pushed to an acyclic
orientation `D'` with a unique source vertex. -/
theorem exists_isPushReachable_isAcyclic_unique_source [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G) (hacyc : D.IsAcyclic) :
    ∃ D' : Digraph V, IsPushReachable D D' ∧ D'.IsAcyclic ∧ ∃! u : V, D'.IsSource u := by
  obtain ⟨D', _, hpush, hacyc', _, huniq⟩ :=
    exists_isPushReachable_isAcyclic_forall_reflTransGen hconn hD hacyc
  exact ⟨D', hpush, hacyc', huniq⟩

end SingleSourceDAG

/-! ### 4. Classical 1-Cop Win on Finite Single-Source DAGs -/

section ClassicalDAGCapture
variable {V : Type*}

/-- In any finite acyclic digraph `D`, a single classical (push-free) cop at `c` captures a robber
at `r` whenever `r` is reachable from `c` along a directed walk in `D`. -/
theorem classicalCapturesFrom_of_isAcyclic_reflTransGen [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {c r : V} (hcr : Relation.ReflTransGen D.Adj c r) :
    ClassicalCapturesFrom D (fun _ : Fin 1 ↦ c) r := by
  suffices ∀ (k : ℕ) {r : V},
      {z : V | Relation.ReflTransGen D.Adj r z}.ncard ≤ k →
      ∀ {c : V}, Relation.ReflTransGen D.Adj c r →
        ClassicalCapturesFrom D (fun _ : Fin 1 ↦ c) r from
    this {z : V | Relation.ReflTransGen D.Adj r z}.ncard le_rfl hcr
  intro k
  induction k with
  | zero =>
    intro r hcard
    have hpos : 0 < {z : V | Relation.ReflTransGen D.Adj r z}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, .refl⟩
    omega
  | succ m ih_outer =>
    intro r hcard c hcr
    obtain ⟨d, hw⟩ := Digraph.exists_avoidWalk_empty_iff_reflTransGen.mpr hcr
    have hwalk : ∀ (n : ℕ) {c₀ : V}, D.AvoidWalk ∅ n c₀ r →
        ClassicalCapturesFrom D (fun _ : Fin 1 ↦ c₀) r := by
      intro n
      induction n with
      | zero =>
        intro c₀ hw₀
        obtain ⟨rfl, -⟩ := Digraph.avoidWalk_zero_iff.mp hw₀
        exact .of_mem_range ⟨0, rfl⟩
      | succ n' ih_inner =>
        intro c₁ hw₀
        cases hw₀ with
        | @step _ _ c' _ _ hcc' hw' =>
          refine .step (fun _ ↦ .move c') (fun _ ↦ .inr hcc') fun _ r' hr' ↦ ?_
          simp only [applyCopActions_one, applyOneCopAction_move] at hr' ⊢
          have hnext : nextCopPos (fun _ : Fin 1 ↦ c₁) (fun _ ↦ .move c') = fun _ ↦ c' := rfl
          rw [hnext]
          rcases hr' with rfl | hrr'
          · exact ih_inner hw'
          · have hc'r : Relation.ReflTransGen D.Adj c' r :=
              Digraph.exists_avoidWalk_empty_iff_reflTransGen.mp ⟨n', hw'⟩
            have hssub : {z : V | Relation.ReflTransGen D.Adj r' z} ⊂
                {z : V | Relation.ReflTransGen D.Adj r z} := by
              refine Set.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ .head hrr' hz, fun heq ↦ ?_⟩
              have hr_mem : r ∈ {z : V | Relation.ReflTransGen D.Adj r z} := .refl
              rw [← heq] at hr_mem
              exact hacyc.not_transGen_self r' (Relation.TransGen.tail' hr_mem hrr')
            have hlt : {z : V | Relation.ReflTransGen D.Adj r' z}.ncard <
                {z : V | Relation.ReflTransGen D.Adj r z}.ncard :=
              Set.ncard_lt_ncard hssub (Set.toFinite _)
            exact ih_outer (by omega) (hc'r.tail hrr')
    exact hwalk d hw

/-- Speed-`1` `Digraph.CopCapturesFrom` form of 1-cop capture along reachability in a finite DAG.
-/
theorem copCapturesFrom_of_isAcyclic_reflTransGen [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {c r : V} (hcr : Relation.ReflTransGen D.Adj c r) :
    D.CopCapturesFrom 1 (fun _ : Fin 1 ↦ c) r :=
  classicalCapturesFrom_iff_copCapturesFrom.mp
    (classicalCapturesFrom_of_isAcyclic_reflTransGen hacyc hcr)

/-- Single-cop weak-push capture from `c` to `r` whenever `c` reaches `r` in a finite DAG. -/
theorem oneCopWeakCaptures_of_isAcyclic_reflTransGen [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {c r : V} (hcr : Relation.ReflTransGen D.Adj c r) :
    OneCopWeakCaptures D c r :=
  weakPushCapturesFrom_fin_one_iff.mp
    (classicalCapturesFrom_of_isAcyclic_reflTransGen hacyc hcr).toWeak

/-- Single-cop strong-push capture from `c` to `r` whenever `c` reaches `r` in a finite DAG. -/
theorem oneCopStrongCaptures_of_isAcyclic_reflTransGen [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {c r : V} (hcr : Relation.ReflTransGen D.Adj c r) :
    OneCopStrongCaptures D c r :=
  (oneCopWeakCaptures_of_isAcyclic_reflTransGen hacyc hcr).toStrong

/-- Every finite quasi-strongly connected DAG is classical 1-cop-win (`D.IsCopWin 1 1`). -/
theorem isCopWin_one_of_isAcyclic_isQuasiStronglyConnected [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (hroot : D.IsQuasiStronglyConnected) : D.IsCopWin 1 1 := by
  obtain ⟨u, hu⟩ := Digraph.isQuasiStronglyConnected_iff.mp hroot
  exact isCopWin_iff_exists_classicalCapturesFrom.mpr
    ⟨fun _ ↦ u, fun r ↦ classicalCapturesFrom_of_isAcyclic_reflTransGen hacyc (hu r)⟩

/-- Every finite quasi-strongly connected DAG has classical cop number `1`. -/
theorem copNumber_eq_one_of_isAcyclic_isQuasiStronglyConnected [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (hroot : D.IsQuasiStronglyConnected) : copNumber D = 1 := by
  obtain ⟨u, -⟩ := Digraph.isQuasiStronglyConnected_iff.mp hroot
  have : Nonempty V := ⟨u⟩
  rw [copNumber_def]
  have h1 : 1 ≤ D.fastCopNumber 1 := D.one_le_fastCopNumber 1
  have hle : D.fastCopNumber 1 ≤ 1 :=
    Digraph.fastCopNumber_le_iff.mpr
      (isCopWin_one_of_isAcyclic_isQuasiStronglyConnected hacyc hroot)
  omega

/-- Every finite DAG with a unique source vertex is classical 1-cop-win (`D.IsCopWin 1 1`). -/
theorem isCopWin_one_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∃! u : V, D.IsSource u) : D.IsCopWin 1 1 :=
  isCopWin_one_of_isAcyclic_isQuasiStronglyConnected hacyc
    ((existsUnique_isSource_iff_isQuasiStronglyConnected hacyc).mp huniq)

/-- Every finite DAG with a unique source vertex has classical oriented cop number `1`. -/
theorem copNumber_eq_one_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∃! u : V, D.IsSource u) : copNumber D = 1 :=
  copNumber_eq_one_of_isAcyclic_isQuasiStronglyConnected hacyc
    ((existsUnique_isSource_iff_isQuasiStronglyConnected hacyc).mp huniq)

/-- Every finite DAG with a unique source vertex is 1-cop weak-push winning. -/
theorem isWeakPushCopWin_one_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∃! u : V, D.IsSource u) : IsWeakPushCopWin D 1 :=
  IsWeakPushCopWin.of_isCopWin (isCopWin_one_of_isAcyclic_unique_isSource hacyc huniq)

/-- Every finite DAG with a unique source vertex has weak-push cop number `1`. -/
theorem weakPushCopNumber_eq_one_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∃! u : V, D.IsSource u) : weakPushCopNumber D = 1 := by
  obtain ⟨u, -⟩ := huniq.exists
  have : Nonempty V := ⟨u⟩
  have h1 : 1 ≤ weakPushCopNumber D := one_le_weakPushCopNumber D
  have hle : weakPushCopNumber D ≤ 1 :=
    weakPushCopNumber_le_iff.mpr (isWeakPushCopWin_one_of_isAcyclic_unique_isSource hacyc huniq)
  omega

/-- Every finite DAG with a unique source vertex is 1-cop strong-push winning. -/
theorem isStrongPushCopWin_one_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∃! u : V, D.IsSource u) : IsStrongPushCopWin D 1 :=
  (isWeakPushCopWin_one_of_isAcyclic_unique_isSource hacyc huniq).toStrong

/-- Every finite DAG with a unique source vertex has strong-push cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_isAcyclic_unique_isSource [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∃! u : V, D.IsSource u) : strongPushCopNumber D = 1 := by
  obtain ⟨u, -⟩ := huniq.exists
  have : Nonempty V := ⟨u⟩
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 :=
    strongPushCopNumber_le_iff.mpr (isStrongPushCopWin_one_of_isAcyclic_unique_isSource hacyc huniq)
  omega

end ClassicalDAGCapture

/-! ### 5. Strong-Push 1-Cop Win on Graphs Pushable to DAGs -/

section MainTheorem
variable {V : Type*}

/-- If an orientation `D` of a finite connected simple graph `G` is push-reachable to an acyclic
digraph `D'`, then one strong-push cop wins on `D`. -/
theorem isStrongPushCopWin_one_of_isPushReachable_isAcyclic [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D D' : Digraph V} (hD : D.IsOrientationOf G)
    (hpush : IsPushReachable D D') (hacyc : D'.IsAcyclic) : IsStrongPushCopWin D 1 := by
  have hD' : D'.IsOrientationOf G := hpush.isOrientationOf_iff.mp hD
  obtain ⟨D'', hpush', hacyc'', huniq''⟩ :=
    exists_isPushReachable_isAcyclic_unique_source hconn hD' hacyc
  exact ((hpush.trans hpush').isStrongPushCopWin_iff 1).mpr
    (isStrongPushCopWin_one_of_isAcyclic_unique_isSource hacyc'' huniq'')

/-- If an orientation `D` of a finite connected simple graph `G` is push-reachable to an acyclic
digraph `D'`, then `strongPushCopNumber D = 1`. -/
theorem strongPushCopNumber_eq_one_of_isPushReachable_isAcyclic [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D D' : Digraph V} (hD : D.IsOrientationOf G)
    (hpush : IsPushReachable D D') (hacyc : D'.IsAcyclic) : strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 :=
    strongPushCopNumber_le_iff.mpr
      (isStrongPushCopWin_one_of_isPushReachable_isAcyclic hconn hD hpush hacyc)
  omega

/-- Every orientation `D` of a finite connected simple graph `G` that can be pushed to a DAG is
1-cop strong-push winning (`IsStrongPushCopWin D 1`). -/
theorem isStrongPushCopWin_one_of_isPushableToDAG [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hdag : IsPushableToDAG D) : IsStrongPushCopWin D 1 := by
  obtain ⟨D', hpush, hacyc⟩ := isPushableToDAG_iff.mp hdag
  exact isStrongPushCopWin_one_of_isPushReachable_isAcyclic hconn hD hpush hacyc

/-- Every orientation `D` of a finite connected simple graph `G` that can be pushed to a DAG has
strong-push cop number $\mathsf{c_{sp}}(D) = 1$. -/
theorem strongPushCopNumber_eq_one_of_isPushableToDAG [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hdag : IsPushableToDAG D) : strongPushCopNumber D = 1 := by
  obtain ⟨D', hpush, hacyc⟩ := isPushableToDAG_iff.mp hdag
  exact strongPushCopNumber_eq_one_of_isPushReachable_isAcyclic hconn hD hpush hacyc

/-- Every acyclic orientation `D` of a finite connected simple graph `G` is 1-cop strong-push
winning. -/
theorem isStrongPushCopWin_one_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hacyc : D.IsAcyclic) : IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isPushableToDAG hconn hD (IsAcyclic.isPushableToDAG hacyc)

/-- Every acyclic orientation `D` of a finite connected simple graph `G` has strong-push cop number
$\mathsf{c_{sp}}(D) = 1$. -/
theorem strongPushCopNumber_eq_one_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hacyc : D.IsAcyclic) : strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isPushableToDAG hconn hD (IsAcyclic.isPushableToDAG hacyc)

end MainTheorem

/-! ### 6. Intended-Domain Separation Witness on `Fin 4` -/

section WitnessFinFour

/-- The 4-vertex diamond simple graph on `Fin 4` (`K₄` minus the edge `{1, 3}`, equivalently the
4-cycle `0-1-2-3-0` together with the chord `0-2`). -/
@[expose, nolint defsWithUnderscore] def diamondGraphFinFour : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma diamondGraphFinFour_def :
    diamondGraphFinFour =
      ⟨fun u v ↦ u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)),
        ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩ := rfl

@[simp, grind =] theorem diamondGraphFinFour_adj (u v : Fin 4) :
    diamondGraphFinFour.Adj u v ↔ u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) := .rfl

/-- `diamondGraphFinFour` is connected. -/
theorem connected_diamondGraphFinFour : diamondGraphFinFour.Connected := by
  have h0 : ∀ v : Fin 4, diamondGraphFinFour.Reachable 0 v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Reachable.refl 0
    · have hadj : diamondGraphFinFour.Adj 0 v :=
        ⟨Ne.symm hv, by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> cases h⟩
      exact hadj.reachable
  exact { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨0⟩ }

/-- `diamondGraphFinFour` is not complete: vertices `1` and `3` are non-adjacent. -/
theorem not_adj_diamondGraphFinFour_one_three : ¬ diamondGraphFinFour.Adj 1 3 := by
  simp [diamondGraphFinFour_adj]

/-- Cyclic orientation of `diamondGraphFinFour` with directed 3-cycle `0 → 1 → 2 → 0` and arcs
`0 → 3` and `3 → 2`. -/
@[expose, nolint defsWithUnderscore] def cyclicDiamondDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

lemma cyclicDiamondDigraph_def :
    cyclicDiamondDigraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩ := rfl

@[simp, grind =] theorem cyclicDiamondDigraph_adj (u v : Fin 4) :
    cyclicDiamondDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := .rfl

/-- `cyclicDiamondDigraph` is an orientation of `diamondGraphFinFour`. -/
theorem isOrientationOf_cyclicDiamondDigraph :
    cyclicDiamondDigraph.IsOrientationOf diamondGraphFinFour := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, cyclicDiamondDigraph_adj,
      iff_false, not_and]
    revert u v; decide
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
      cyclicDiamondDigraph_adj, diamondGraphFinFour_adj]
    revert u v; decide

/-- `cyclicDiamondDigraph` is not acyclic, since `0 → 1 → 2 → 0` forms a directed 3-cycle. -/
theorem not_isAcyclic_cyclicDiamondDigraph : ¬ cyclicDiamondDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro h
  have h01 : cyclicDiamondDigraph.Adj 0 1 := by simp
  have h12 : cyclicDiamondDigraph.Adj 1 2 := by simp
  have h20 : cyclicDiamondDigraph.Adj 2 0 := by simp
  exact h 0 (((Relation.TransGen.single h01).tail h12).tail h20)

private def pushedDiamondRank : Fin 4 → ℕ
  | 0 => 2
  | 1 => 0
  | 2 => 3
  | 3 => 1

private lemma pushedDiamondRank_lt_of_adj {u v : Fin 4}
    (h : (pushVertex cyclicDiamondDigraph 0).Adj u v) :
    pushedDiamondRank u < pushedDiamondRank v := by
  have hxor : ∀ {P Q : Prop}, Xor P Q ↔ (P ∧ ¬ Q) ∨ (Q ∧ ¬ P) := .rfl
  simp only [pushVertex_adj, cyclicDiamondDigraph_adj, hxor] at h
  revert h u v; decide

/-- Pushing vertex `0` in `cyclicDiamondDigraph` yields a DAG (with topological order
`1 < 3 < 0 < 2`). -/
theorem isAcyclic_pushVertex_cyclicDiamondDigraph_zero :
    (pushVertex cyclicDiamondDigraph 0).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hlt : ∀ {u v : Fin 4},
      Relation.TransGen (pushVertex cyclicDiamondDigraph 0).Adj u v →
        pushedDiamondRank u < pushedDiamondRank v := by
    intro u v ht
    induction ht with
    | single hadj => exact pushedDiamondRank_lt_of_adj hadj
    | tail _ hadj ih => exact ih.trans (pushedDiamondRank_lt_of_adj hadj)
  exact fun v hvv ↦ Nat.lt_irrefl _ (hlt hvv)

/-- `cyclicDiamondDigraph` is pushable to a DAG. -/
theorem isPushableToDAG_cyclicDiamondDigraph : IsPushableToDAG cyclicDiamondDigraph :=
  ⟨pushVertex cyclicDiamondDigraph 0, .of_pushVertex cyclicDiamondDigraph 0,
    isAcyclic_pushVertex_cyclicDiamondDigraph_zero⟩

/-- One strong-push cop wins on `cyclicDiamondDigraph`:
$\mathsf{c_{sp}}(\mathrm{cyclicDiamondDigraph}) = 1$. -/
theorem strongPushCopNumber_cyclicDiamondDigraph :
    strongPushCopNumber cyclicDiamondDigraph = 1 :=
  strongPushCopNumber_eq_one_of_isPushableToDAG connected_diamondGraphFinFour
    isOrientationOf_cyclicDiamondDigraph isPushableToDAG_cyclicDiamondDigraph

private def diamondEvadeTarget : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | 3 => 0

private lemma diamondEvade_step {u v : Fin 4}
    (hmove : v = u ∨ cyclicDiamondDigraph.Adj u v) :
    diamondEvadeTarget u ≠ v ∧ diamondEvadeTarget v ≠ v ∧
      (diamondEvadeTarget v = diamondEvadeTarget u ∨
        cyclicDiamondDigraph.Adj (diamondEvadeTarget u) (diamondEvadeTarget v)) := by
  simp only [cyclicDiamondDigraph_adj] at hmove ⊢
  revert hmove u v; decide

/-- Without push ability, a single classical cop cannot capture the robber on
`cyclicDiamondDigraph`, so $1 < c(\mathrm{cyclicDiamondDigraph})$. -/
theorem one_lt_copNumber_cyclicDiamondDigraph : 1 < copNumber cyclicDiamondDigraph := by
  rw [copNumber_def]
  refine Digraph.lt_fastCopNumber_of_invariant
    (fun c r ↦ r = diamondEvadeTarget (c 0))
    (fun c₀ ↦ ⟨diamondEvadeTarget (c₀ 0), rfl⟩) ?_
  intro c r hr c' hmove
  subst hr
  obtain ⟨hne_u, hne_v, hstay | hadj⟩ := diamondEvade_step (Digraph.isLegalCopMove_iff.mp hmove 0)
  · refine ⟨diamondEvadeTarget (c' 0), ?_, rfl⟩
    rw [hstay]
    exact .refl fun ⟨i, hi⟩ ↦ hne_u ((Fin.eq_zero i ▸ hi).symm)
  · refine ⟨diamondEvadeTarget (c' 0), ?_, rfl⟩
    exact Digraph.robberReachable_iff.mpr ⟨1, le_rfl,
      .step (fun ⟨i, hi⟩ ↦ hne_u ((Fin.eq_zero i ▸ hi).symm)) hadj
        (.refl fun ⟨i, hi⟩ ↦ hne_v ((Fin.eq_zero i ▸ hi).symm))⟩

/-- The classical oriented cop number of `cyclicDiamondDigraph` is `2`. -/
theorem copNumber_cyclicDiamondDigraph : copNumber cyclicDiamondDigraph = 2 := by
  have hgt : 1 < copNumber cyclicDiamondDigraph := one_lt_copNumber_cyclicDiamondDigraph
  have hwin2 : cyclicDiamondDigraph.IsCopWin 1 2 := by
    let c₀ : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 0 else 2
    refine Digraph.isCopWin_iff.mpr ⟨c₀, fun r₀ ↦ ?_⟩
    rcases (by revert r₀; decide : r₀ = 0 ∨ r₀ = 2 ∨ r₀ = 1 ∨ r₀ = 3) with
      rfl | rfl | rfl | rfl
    · exact .of_mem_range ⟨0, rfl⟩
    · exact .of_mem_range ⟨1, rfl⟩
    · let c₁ : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
      have hleg : cyclicDiamondDigraph.IsLegalCopMove c₀ c₁ :=
        Digraph.isLegalCopMove_iff.mpr fun i ↦ by
          rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl
          · exact .inr (by simp [c₀, c₁])
          · exact .inl rfl
      exact .step c₁ hleg fun r' hr' ↦ (hr'.left_notMem ⟨0, rfl⟩).elim
    · let c₁ : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 3 else 2
      have hleg : cyclicDiamondDigraph.IsLegalCopMove c₀ c₁ :=
        Digraph.isLegalCopMove_iff.mpr fun i ↦ by
          rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl
          · exact .inr (by simp [c₀, c₁])
          · exact .inl rfl
      exact .step c₁ hleg fun r' hr' ↦ (hr'.left_notMem ⟨0, rfl⟩).elim
  rw [copNumber_def] at hgt ⊢
  have hle : cyclicDiamondDigraph.fastCopNumber 1 ≤ 2 :=
    Digraph.fastCopNumber_le_iff.mpr hwin2
  omega

/-- Joint intended-domain benchmark on `Fin 4`: `cyclicDiamondDigraph` is a non-acyclic orientation
of the connected, non-complete simple graph `diamondGraphFinFour` that is pushable to a DAG and
strictly separates strong-push cop number (`1`) from classical cop number (`2`). -/
theorem cyclicDiamondDigraph_benchmark :
    diamondGraphFinFour.Connected ∧
      ¬ diamondGraphFinFour.Adj 1 3 ∧
      cyclicDiamondDigraph.IsOrientationOf diamondGraphFinFour ∧
      ¬ cyclicDiamondDigraph.IsAcyclic ∧
      IsPushableToDAG cyclicDiamondDigraph ∧
      strongPushCopNumber cyclicDiamondDigraph = 1 ∧
      copNumber cyclicDiamondDigraph = 2 :=
  ⟨connected_diamondGraphFinFour, not_adj_diamondGraphFinFour_one_three,
    isOrientationOf_cyclicDiamondDigraph, not_isAcyclic_cyclicDiamondDigraph,
    isPushableToDAG_cyclicDiamondDigraph, strongPushCopNumber_cyclicDiamondDigraph,
    copNumber_cyclicDiamondDigraph⟩

end WitnessFinFour

end Papers.arxiv_2505_21450
