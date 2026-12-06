module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Tactic.TFAE

/-!
# Stress Interval Characterizations, Cut-Vertex Decomposition, and s-Trivial Graphs

Formalizes the structural properties of stress intervals and `s`-trivial graphs from Section 2
of Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin,
Polona Repolusk, and Rishi Ranjan Singh, *On the stress transit function* (`arXiv:2502.09153`),
under standard Lean axioms.

## Main declarations

- **Distance ordering & stress convexity**: `getVert_dist_eq_of_isGeodesic`,
  `dist_injOn_stressInterval`, `stressInterval_order_along_geodesic`,
  `isStressConvex_stressInterval`.
- **Menger & two-element stress intervals**: `menger_internallyDisjoint_eq_minVertexCut`,
  `stressInterval_eq_pair_iff`.
- **Cut-vertex & geodesic-interval characterizations**:
  `isCutVertex_induce_geodesicInterval_of_mem_stressInterval`,
  `stressInterval_eq_cutVertices_union_pair`,
  `mem_stressInterval_iff_geodesicInterval_union`.
- **`s`-trivial graphs & product operations**: `IsStressTrivial`, `isStressTrivial_tfae`,
  `isStressTrivial_top`, `isStressTrivial_completeGraph`, `isStressTrivial_cycleGraph_four`,
  `isStressTrivial_join`, `isStressTrivial_subst`.

## Source correspondence

- `main.tex`, Section 2: Remark 1 (`\label{st}`), Proposition 2,
  Theorem 3 (`\label{thm:Menger}`), Theorem 4 (`\label{p:S eq u,v}`), Lemma 5
  (`\label{l:cutVertices}`), Proposition 6 (`\label{s-interval}`), Corollary 7, Proposition 8
  (`\label{s-trivial}`), Corollary 9 (`\label{join}`), and Corollary 10.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### 1. Distance Ordering Along Geodesics and Stress Convexity -/

section OrderingAndConvexity

variable {V : Type*}

private lemma dist_triangle_of_reachable_right {G : SimpleGraph V} {u w v : V}
    (hwv : G.Reachable w v) :
    G.dist u v ≤ G.dist u w + G.dist w v := by
  by_cases huw : G.Reachable u w
  · obtain ⟨r₁, hr₁⟩ := huw.exists_walk_length_eq_dist
    obtain ⟨r₂, hr₂⟩ := hwv.exists_walk_length_eq_dist
    calc G.dist u v ≤ (r₁.append r₂).length := dist_le (r₁.append r₂)
      _ = G.dist u w + G.dist w v := by rw [Walk.length_append, hr₁, hr₂]
  · have huv : ¬G.Reachable u v := fun huv ↦ huw (huv.trans hwv.symm)
    rw [dist_eq_zero_of_not_reachable huv]
    exact Nat.zero_le _

/-- Any vertex `x` lying on a geodesic walk `p : G.Walk u v` occurs at index `G.dist u x` along
`p`, i.e., `p.getVert (G.dist u x) = x`. -/
theorem getVert_dist_eq_of_isGeodesic {G : SimpleGraph V} {u v x : V} {p : G.Walk u v}
    (hp : p.IsGeodesic) (hx : x ∈ p.support) :
    p.getVert (G.dist u x) = x := by
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  have hq₁ : q₁.IsGeodesic := hp.of_append_left
  have hd : G.dist u x = q₁.length := hq₁.symm
  rw [hd, Walk.getVert_append]
  simp

/-- Distance from `u` is injective on the stress interval `S_G(u, v)`. -/
theorem dist_injOn_stressInterval (G : SimpleGraph V) (u v : V) :
    Set.InjOn (G.dist u) (stressInterval G u v) := by
  intro x hx y hy hdist
  obtain ⟨huv, hx_all⟩ := mem_stressInterval.mp hx
  obtain ⟨_, hy_all⟩ := mem_stressInterval.mp hy
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  rw [← getVert_dist_eq_of_isGeodesic hp (hx_all p hp),
    ← getVert_dist_eq_of_isGeodesic hp (hy_all p hp), hdist]

/-- On any geodesic `p : G.Walk u v`, the index of `x ∈ p.support` in `p.support` equals
`G.dist u x`. -/
theorem idxOf_support_eq_dist_of_isGeodesic [DecidableEq V] {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsGeodesic) (hx : x ∈ p.support) :
    p.support.idxOf x = G.dist u x := by
  have hnodup : p.support.Nodup := hp.isPath.support_nodup
  have hlt_idx : p.support.idxOf x < p.support.length := List.idxOf_lt_length_iff.mpr hx
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  have hd : G.dist u x = q₁.length := hp.of_append_left.symm
  have hlt_d : G.dist u x < (q₁.append q₂).support.length := by
    rw [Walk.length_support, Walk.length_append, hd]
    omega
  have hle : G.dist u x ≤ (q₁.append q₂).length := by
    rw [hd, Walk.length_append]
    exact Nat.le_add_right _ _
  exact (hnodup.getElem_inj_iff (hi := hlt_idx) (hj := hlt_d)).mp (by
    rw [List.getElem_idxOf, ← Walk.getVert_eq_support_getElem (q₁.append q₂) hle]
    exact (getVert_dist_eq_of_isGeodesic hp hx).symm)

/-- Every geodesic `p : G.Walk u v` visits the vertices of `S_G(u, v)` in nondecreasing order of
their distance from `u`. -/
theorem stressInterval_order_along_geodesic [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsGeodesic) {x y : V}
    (hx : x ∈ stressInterval G u v) (hy : y ∈ stressInterval G u v) :
    p.support.idxOf x ≤ p.support.idxOf y ↔ G.dist u x ≤ G.dist u y := by
  rw [idxOf_support_eq_dist_of_isGeodesic hp ((mem_stressInterval.mp hx).2 p hp),
    idxOf_support_eq_dist_of_isGeodesic hp ((mem_stressInterval.mp hy).2 p hp)]

/-- Every stress interval `S_G(u, v)` is stress convex in `G`. -/
theorem isStressConvex_stressInterval (G : SimpleGraph V) (u v : V) :
    IsStressConvex G (stressInterval G u v) := by
  intro x y hx hy z hz
  obtain ⟨huv, hx_all⟩ := mem_stressInterval.mp hx
  obtain ⟨_, hy_all⟩ := mem_stressInterval.mp hy
  obtain ⟨_, hz_all⟩ := mem_stressInterval.mp hz
  refine ⟨huv, fun p hp ↦ ?_⟩
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hx_all p hp)
  have hy_mem : y ∈ (p₁.append p₂).support := hp_eq ▸ hy_all p hp
  rw [Walk.mem_support_append_iff] at hy_mem
  rcases hy_mem with hy₁ | hy₂
  · obtain ⟨r₁, r₂, hp₁_eq⟩ := Walk.mem_support_iff_exists_append.mp hy₁
    have hp₁_geo : (r₁.append r₂).IsGeodesic := hp₁_eq ▸ (hp_eq ▸ hp).of_append_left
    have hr₂_geo : r₂.reverse.IsGeodesic := hp₁_geo.of_append_right.reverse
    have hz_mem : z ∈ r₂.support := by
      simpa [Walk.support_reverse] using hz_all r₂.reverse hr₂_geo
    rw [hp_eq, hp₁_eq]
    simp [Walk.mem_support_append_iff, hz_mem]
  · obtain ⟨q₁, q₂, hp₂_eq⟩ := Walk.mem_support_iff_exists_append.mp hy₂
    have hp₂_geo : (q₁.append q₂).IsGeodesic := hp₂_eq ▸ (hp_eq ▸ hp).of_append_right
    have hz_mem : z ∈ q₁.support := hz_all q₁ hp₂_geo.of_append_left
    rw [hp_eq, hp₂_eq]
    simp [Walk.mem_support_append_iff, hz_mem]

end OrderingAndConvexity

/-! ### 2. Menger's Theorem and Two-Element Stress Intervals -/

section MengerAndTwoElement

variable {V : Type*}

/-- Vertex form of Menger's theorem: for distinct nonadjacent vertices `s` and `t` of a finite
simple graph `G`, the maximum number of pairwise internally vertex-disjoint `s,t`-paths equals
the minimum cardinality of a vertex cut separating `s` and `t`. -/
theorem menger_internallyDisjoint_eq_minVertexCut [Finite V] {G : SimpleGraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬G.Adj s t) :
    sSup {k : ℕ | ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)} =
    sInf {c : ℕ | ∃ X : Finset V, ∃ (hs : s ∉ X) (ht : t ∉ X),
      ¬(G.induce (X : Set V)ᶜ).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧ X.card = c} := by
  obtain ⟨k, P, X, _, hP, hdisj, hs, ht, hX, hk⟩ :=
    SimpleGraph.exists_paths_vertexSeparator_card_eq hst hadj
  have hkA : k ∈ {k : ℕ | ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)} := ⟨P, hP, hdisj⟩
  have hkB : k ∈ {c : ℕ | ∃ X : Finset V, ∃ (hs : s ∉ X) (ht : t ∉ X),
      ¬(G.induce (X : Set V)ᶜ).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧ X.card = c} := ⟨X, hs, ht, hX, hk⟩
  have hA_ub : ∀ m ∈ {k : ℕ | ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)}, m ≤ k := by
    rintro m ⟨P', _, hdisj'⟩
    have hle := SimpleGraph.card_le_card_of_not_reachable_induce hdisj' hs ht hX
    simpa [hk] using hle
  have hsSup : sSup {k : ℕ | ∃ P : Fin k → G.Walk s t, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)} = k := by
    apply le_antisymm
    · exact csSup_le ⟨k, hkA⟩ hA_ub
    · exact le_csSup ⟨k, hA_ub⟩ hkA
  have hsInf : sInf {c : ℕ | ∃ X : Finset V, ∃ (hs : s ∉ X) (ht : t ∉ X),
      ¬(G.induce (X : Set V)ᶜ).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ∧ X.card = c} = k := by
    apply le_antisymm
    · exact Nat.sInf_le hkB
    · refine le_csInf ⟨k, hkB⟩ ?_
      rintro c ⟨X', hs', ht', hX', rfl⟩
      simpa using SimpleGraph.card_le_card_of_not_reachable_induce hdisj hs' ht' hX'
  exact hsSup.trans hsInf.symm

section GeodesicLayerDAG

open TauCeti

/-- Directed geodesic-layer arrow family from `u`: an arrow from `a` to `b` exists when `G.Adj a b`
and `G.dist u a + 1 = G.dist u b`. -/
private def geodesicLayerQuiver (G : SimpleGraph V) (u : V) : V → V → Type :=
  fun a b ↦ PLift (G.Adj a b ∧ G.dist u a + 1 = G.dist u b)

private def arrowWalkToWalk {G : SimpleGraph V} {u a : V} :
    {b : V} → ArrowWalk (geodesicLayerQuiver G u) a b → G.Walk a b
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ w e => (arrowWalkToWalk w).concat e.down.1

private theorem length_arrowWalkToWalk {G : SimpleGraph V} {u a b : V}
    (w : ArrowWalk (geodesicLayerQuiver G u) a b) :
    (arrowWalkToWalk w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    simp only [arrowWalkToWalk, Walk.length_concat, ih]
    rfl

private theorem support_arrowWalkToWalk {G : SimpleGraph V} {u a b : V}
    (w : ArrowWalk (geodesicLayerQuiver G u) a b) :
    (arrowWalkToWalk w).support = w.vertices := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    simp only [arrowWalkToWalk, Walk.support_concat, ih]
    simp [ArrowWalk.vertices]

private theorem dist_add_length_of_arrowWalk {G : SimpleGraph V} {u a b : V}
    (w : ArrowWalk (geodesicLayerQuiver G u) a b) :
    G.dist u a + w.length = G.dist u b := by
  induction w with
  | nil => simp [ArrowWalk.length]
  | cons _ e ih =>
    have hstep : G.dist u _ + 1 = G.dist u _ := e.down.2
    simp only [ArrowWalk.length, Quiver.Path.length_cons] at ih ⊢
    omega

private theorem isGeodesic_arrowWalkToWalk {G : SimpleGraph V} {u v : V}
    (w : ArrowWalk (geodesicLayerQuiver G u) u v) :
    (arrowWalkToWalk w).IsGeodesic := by
  change (arrowWalkToWalk w).length = G.dist u v
  rw [length_arrowWalkToWalk]
  have h := dist_add_length_of_arrowWalk w
  simpa using h

private def walkToArrowWalk {G : SimpleGraph V} {u v : V} :
    {a : V} → (p : G.Walk a v) → G.dist u a + p.length = G.dist u v →
      ArrowWalk (geodesicLayerQuiver G u) a v
  | a, .nil, _ => ArrowWalk.nil a
  | _, .cons (u := a) (v := b) hadj q, hp =>
    have hstep : G.dist u a + 1 = G.dist u b := by
      have h1 : G.dist u b ≤ G.dist u a + 1 := by
        calc G.dist u b ≤ G.dist u a + G.dist a b :=
              dist_triangle_of_reachable_right hadj.reachable
          _ ≤ G.dist u a + hadj.toWalk.length := Nat.add_le_add_left (dist_le _) _
          _ = G.dist u a + 1 := by simp
      have h2 : G.dist u v ≤ G.dist u b + q.length := by
        calc G.dist u v ≤ G.dist u b + G.dist b v :=
              dist_triangle_of_reachable_right ⟨q⟩
          _ ≤ G.dist u b + q.length := Nat.add_le_add_left (dist_le q) _
      simp only [Walk.length_cons] at hp
      omega
    have hq : G.dist u b + q.length = G.dist u v := by
      simp only [Walk.length_cons] at hp
      omega
    ((ArrowWalk.nil a).cons ⟨⟨hadj, hstep⟩⟩).comp (walkToArrowWalk q hq)

private theorem vertices_walkToArrowWalk {G : SimpleGraph V} {u v a : V} (p : G.Walk a v)
    (hp : G.dist u a + p.length = G.dist u v) :
    (walkToArrowWalk p hp).vertices = p.support := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    rw [walkToArrowWalk, ArrowWalk.vertices, @Quiver.Path.vertices_comp _ ⟨_⟩]
    simp only [ArrowWalk.vertices] at ih
    simp [ih, Quiver.Path.vertices]

/-- Characterization of `S_G(u, v) = {u, v}` for distinct reachable vertices `u ≠ v` in a finite
simple graph: either `u` and `v` are adjacent or there exist two internally disjoint shortest
`u,v`-walks. -/
theorem stressInterval_eq_pair_iff_of_reachable [Finite V] {G : SimpleGraph V} {u v : V}
    (hreach : G.Reachable u v) (huv : u ≠ v) :
    stressInterval G u v = {u, v} ↔
      G.Adj u v ∨
        ∃ p q : G.Walk u v, p.IsGeodesic ∧ q.IsGeodesic ∧ p ≠ q ∧ p.InternallyDisjoint q := by
  constructor
  · intro hS
    by_cases hadj : G.Adj u v
    · exact Or.inl hadj
    · refine Or.inr ?_
      have hempty : IsEmpty (geodesicLayerQuiver G u u v) :=
        ⟨fun e ↦ hadj e.down.1⟩
      obtain ⟨k, P, X, _, _, hdisj, huX, hvX, hX, hk⟩ :=
        TauCeti.exists_paths_vertexSeparator_card_eq (Q := geodesicLayerQuiver G u) huv hempty
      have hk_ne_zero : k ≠ 0 := by
        intro hk0
        have hX0 : X = ∅ := Finset.card_eq_zero.mp (hk.trans hk0)
        obtain ⟨g, hg⟩ := hreach.exists_walk_length_eq_dist
        have hg' : G.dist u u + g.length = G.dist u v := by simpa using hg
        refine hX (reachableAvoiding_def.mpr ⟨walkToArrowWalk g hg', ?_⟩)
        intro z _ hzX
        rw [hX0] at hzX
        exact Finset.notMem_empty z hzX
      have hk_ne_one : k ≠ 1 := by
        intro hk1
        obtain ⟨x, hxX⟩ := Finset.card_eq_one.mp (hk.trans hk1)
        have hxu : x ≠ u := fun h ↦ huX (hxX ▸ Finset.mem_singleton.mpr h.symm)
        have hxv : x ≠ v := fun h ↦ hvX (hxX ▸ Finset.mem_singleton.mpr h.symm)
        have hx_mem : x ∈ stressInterval G u v := by
          refine ⟨hreach, fun g hg ↦ ?_⟩
          by_contra hxn
          have hg' : G.dist u u + g.length = G.dist u v := by simpa using hg
          refine hX (reachableAvoiding_def.mpr ⟨walkToArrowWalk g hg', ?_⟩)
          intro z hz hzX
          rw [vertices_walkToArrowWalk] at hz
          rw [hxX, Finset.mem_coe, Finset.mem_singleton] at hzX
          exact hxn (hzX ▸ hz)
        rw [hS] at hx_mem
        rcases hx_mem with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl
      have hk2 : 2 ≤ k := by omega
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1]
      let p : G.Walk u v := arrowWalkToWalk (P i0)
      let q : G.Walk u v := arrowWalkToWalk (P i1)
      have hp_geo : p.IsGeodesic := isGeodesic_arrowWalkToWalk (P i0)
      have hq_geo : q.IsGeodesic := isGeodesic_arrowWalkToWalk (P i1)
      have hpq_disj : p.InternallyDisjoint q := by
        rw [Walk.internallyDisjoint_def]
        intro z hzp hzq
        rw [support_arrowWalkToWalk] at hzp hzq
        exact ArrowWalk.internallyDisjoint_def.mp (hdisj hi01) z hzp hzq
      have hpq_ne : p ≠ q := by
        intro heq
        obtain ⟨z, hzp, hzu, hzv⟩ := p.exists_mem_support_ne_ne huv hadj
        have hzq : z ∈ q.support := heq ▸ hzp
        exact (Walk.internallyDisjoint_def.mp hpq_disj z hzp hzq).elim hzu hzv
      exact ⟨p, q, hp_geo, hq_geo, hpq_ne, hpq_disj⟩
  · rintro (hadj | ⟨p, q, hp, hq, _, hdisj⟩)
    · exact stressInterval_of_adj hadj
    · apply Set.Subset.antisymm
      · intro x ⟨_, hx⟩
        exact Walk.internallyDisjoint_def.mp hdisj x (hx p hp) (hx q hq)
      · intro x hx
        rcases hx with rfl | rfl
        · exact left_mem_stressInterval hreach
        · exact right_mem_stressInterval hreach

/-- For distinct vertices `u ≠ v` in a connected finite simple graph `G`, `S_G(u, v) = {u, v}`
if and only if `u` and `v` are adjacent or joined by at least two internally disjoint shortest
`u,v`-walks. -/
theorem stressInterval_eq_pair_iff [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : u ≠ v) :
    stressInterval G u v = {u, v} ↔
      G.Adj u v ∨
        ∃ p q : G.Walk u v, p.IsGeodesic ∧ q.IsGeodesic ∧ p ≠ q ∧ p.InternallyDisjoint q :=
  stressInterval_eq_pair_iff_of_reachable (hconn u v) huv

end GeodesicLayerDAG

end MengerAndTwoElement

/-! ### 3. Cut-Vertex and Geodesic-Interval Characterizations of Stress Intervals -/

section CutVertexCharacterization

variable {V : Type*}

/-- Every interior vertex `x ∈ S_G(u, v) \ {u, v}` of a stress interval is a cut vertex of the
induced subgraph `G[I_G(u, v)]`. -/
theorem isCutVertex_induce_geodesicInterval_of_mem_stressInterval {G : SimpleGraph V}
    {u v x : V} (hx : x ∈ stressInterval G u v) (hxu : x ≠ u) (hxv : x ≠ v) :
    (G.induce (geodesicInterval G u v)).IsCutVertex
      ⟨x, stressInterval_subset_geodesicInterval G u v hx⟩ := by
  let I := geodesicInterval G u v
  have hxI : x ∈ I := stressInterval_subset_geodesicInterval G u v hx
  obtain ⟨huv, _⟩ := mem_stressInterval.mp hx
  have huI : u ∈ I := stressInterval_subset_geodesicInterval G u v (left_mem_stressInterval huv)
  have hvI : v ∈ I := stressInterval_subset_geodesicInterval G u v (right_mem_stressInterval huv)
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨⟨u, huI⟩, ⟨v, hvI⟩, fun h ↦ hxu (congrArg Subtype.val h).symm,
    fun h ↦ hxv (congrArg Subtype.val h).symm, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := huv.exists_walk_length_eq_dist
    exact ⟨g.induce I fun z hz ↦ ⟨g, hg, hz⟩⟩
  · intro p
    by_contra hxp
    have hux : G.Reachable u x := (mem_geodesicInterval_iff_dist.mp hxI).1
    have hdux_pos : 0 < G.dist u x :=
      Nat.pos_of_ne_zero fun hd0 ↦ hxu (hux.dist_eq_zero_iff.mp hd0).symm
    have hlt_end : ∀ (a b : I) (w : (G.induce I).Walk a b),
        ⟨x, hxI⟩ ∉ w.support → G.dist u a.1 < G.dist u x → G.dist u b.1 < G.dist u x := by
      intro a b w hxw ha
      induction w with
      | nil => exact ha
      | @cons a c b hadj q ih =>
        rw [Walk.support_cons, List.mem_cons, not_or] at hxw
        obtain ⟨_, hxw2⟩ := hxw
        have hac : G.Adj a.1 c.1 := hadj
        have hcx : c ≠ ⟨x, hxI⟩ := fun h ↦ hxw2 (h ▸ Walk.start_mem_support q)
        have hc_le : G.dist u c.1 ≤ G.dist u x := by
          have h1 : G.dist u c.1 ≤ G.dist u a.1 + 1 := by
            calc G.dist u c.1 ≤ G.dist u a.1 + G.dist a.1 c.1 :=
                  dist_triangle_of_reachable_right hac.reachable
              _ ≤ G.dist u a.1 + hac.toWalk.length := Nat.add_le_add_left (dist_le _) _
              _ = G.dist u a.1 + 1 := by simp
          omega
        have hc_ne : G.dist u c.1 ≠ G.dist u x := by
          intro hceq
          obtain ⟨gc, hgc, hcmem⟩ := c.property
          have hxmem : x ∈ gc.support := (mem_stressInterval.mp hx).2 gc hgc
          have hval : c.1 = x := by
            rw [← getVert_dist_eq_of_isGeodesic hgc hcmem,
              ← getVert_dist_eq_of_isGeodesic hgc hxmem, hceq]
          exact hcx (Subtype.ext hval)
        exact ih hxw2 (by omega)
    have hdv : G.dist u v < G.dist u x := hlt_end ⟨u, huI⟩ ⟨v, hvI⟩ p hxp (by simpa using hdux_pos)
    have hdist_eq := (mem_geodesicInterval_iff_dist.mp hxI).2.2
    omega

private theorem mem_support_induce_iff {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s) (x : s) :
    x ∈ (p.induce s hp).support ↔ x.1 ∈ p.support := by
  simp [Walk.support_induce]

/-- In any connected simple graph `G`, the stress interval `S_G(u, v)` consists of `u`, `v`,
and all cut vertices of `G[I_G(u, v)]`. -/
theorem stressInterval_eq_cutVertices_union_pair {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    stressInterval G u v =
      {x : V | ∃ hx : x ∈ geodesicInterval G u v,
        (G.induce (geodesicInterval G u v)).IsCutVertex ⟨x, hx⟩} ∪ {u, v} := by
  let I := geodesicInterval G u v
  have huv : G.Reachable u v := hconn u v
  have huI : u ∈ I := stressInterval_subset_geodesicInterval G u v (left_mem_stressInterval huv)
  have hvI : v ∈ I := stressInterval_subset_geodesicInterval G u v (right_mem_stressInterval huv)
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hxu : x = u
    · exact Or.inr (Or.inl hxu)
    · by_cases hxv : x = v
      · exact Or.inr (Or.inr hxv)
      · exact Or.inl ⟨stressInterval_subset_geodesicInterval G u v hx,
          isCutVertex_induce_geodesicInterval_of_mem_stressInterval hx hxu hxv⟩
  · rintro x (⟨hxI, hcut⟩ | (rfl | rfl))
    · by_cases hxu : x = u
      · subst hxu; exact left_mem_stressInterval huv
      · by_cases hxv : x = v
        · subst hxv; exact right_mem_stressInterval huv
        · refine ⟨huv, fun p hp ↦ ?_⟩
          by_contra hxp
          let hp' : (G.induce I).Walk ⟨u, huI⟩ ⟨v, hvI⟩ :=
            p.induce I fun z hz ↦ ⟨p, hp, hz⟩
          have hx_not_p' : ⟨x, hxI⟩ ∉ hp'.support :=
            (mem_support_induce_iff (s := I) p (fun z hz ↦ ⟨p, hp, hz⟩) ⟨x, hxI⟩).not.mpr hxp
          have reach_uv : ∀ y : I, y ≠ ⟨x, hxI⟩ →
              ∃ c : I, (c = ⟨u, huI⟩ ∨ c = ⟨v, hvI⟩) ∧
                ∃ w : (G.induce I).Walk y c, ⟨x, hxI⟩ ∉ w.support := by
            intro y hyx
            obtain ⟨gy, hgy, hymem⟩ := y.property
            obtain ⟨g₁, g₂, hgy_eq⟩ := Walk.mem_support_iff_exists_append.mp hymem
            have hgy' : (g₁.append g₂).IsGeodesic := hgy_eq ▸ hgy
            have hsub₁ : ∀ z ∈ g₁.support, z ∈ I := fun z hz ↦
              ⟨g₁.append g₂, hgy', by simp [Walk.mem_support_append_iff, hz]⟩
            have hsub₂ : ∀ z ∈ g₂.support, z ∈ I := fun z hz ↦
              ⟨g₁.append g₂, hgy', by simp [Walk.mem_support_append_iff, hz]⟩
            by_cases hx₁ : x ∈ g₁.support
            · have hx₂ : x ∉ g₂.support := fun hx₂ ↦
                hgy'.isPath.ne_of_mem_support_of_append
                  (fun h ↦ hyx (Subtype.ext h.symm)) hx₁ hx₂ rfl
              refine ⟨⟨v, hvI⟩, Or.inr rfl, g₂.induce I hsub₂, ?_⟩
              rw [mem_support_induce_iff]
              exact hx₂
            · refine ⟨⟨u, huI⟩, Or.inl rfl, g₁.reverse.induce I fun z hz ↦ ?_, ?_⟩
              · rw [Walk.support_reverse, List.mem_reverse] at hz
                exact hsub₁ z hz
              · rw [mem_support_induce_iff, Walk.support_reverse, List.mem_reverse]
                exact hx₁
          obtain ⟨a, b, hax, hbx, _, hall⟩ :=
            SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
          obtain ⟨ca, hca, wa, hwa⟩ := reach_uv a hax
          obtain ⟨cb, hcb, wb, hwb⟩ := reach_uv b hbx
          have hmid : ∃ wm : (G.induce I).Walk ca cb, ⟨x, hxI⟩ ∉ wm.support := by
            rcases hca with rfl | rfl <;> rcases hcb with rfl | rfl
            · exact ⟨Walk.nil, by simp [hxu]⟩
            · exact ⟨hp', hx_not_p'⟩
            · refine ⟨hp'.reverse, fun hmem ↦ ?_⟩
              rw [Walk.support_reverse, List.mem_reverse] at hmem
              exact hx_not_p' hmem
            · exact ⟨Walk.nil, by simp [hxv]⟩
          obtain ⟨wm, hwm⟩ := hmid
          have hx_all := hall ((wa.append wm).append wb.reverse)
          simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx_all
          rcases hx_all with (hx_a | hx_m) | hx_b
          · exact hwa hx_a
          · exact hwm hx_m
          · exact hwb hx_b
    · exact left_mem_stressInterval huv
    · exact right_mem_stressInterval huv

/-- Along any geodesic walk `p : G.Walk u v`, the vertex at step `d ≤ p.length` has distance `d`
from `u`. -/
theorem dist_getVert_of_isGeodesic {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsGeodesic) {d : ℕ} (hd : d ≤ p.length) :
    G.dist u (p.getVert d) = d := by
  induction p generalizing d with
  | nil =>
    simp only [Walk.length_nil, Nat.le_zero] at hd
    subst hd
    simp
  | @cons u w v hadj q ih =>
    cases d with
    | zero => simp
    | succ k =>
      simp only [Walk.length_cons, Nat.succ_le_succ_iff] at hd
      have hq : q.IsGeodesic := hp.of_isSubwalk (Walk.isSubwalk_cons q hadj)
      have ihk : G.dist w (q.getVert k) = k := ih hq hd
      have hmem : q.getVert k ∈ geodesicInterval G w v :=
        ⟨q, hq, Walk.getVert_mem_support q k⟩
      have hsplit : G.dist w (q.getVert k) + G.dist (q.getVert k) v = G.dist w v :=
        (mem_geodesicInterval_iff_dist.mp hmem).2.2
      have hle : G.dist u (q.getVert k) ≤ k + 1 := by
        have h1 : G.dist u (q.getVert k) ≤ G.dist u w + G.dist w (q.getVert k) :=
          dist_triangle_of_reachable_right ⟨q.take k⟩
        have h2 : G.dist u w ≤ 1 := by
          simpa using dist_le hadj.toWalk
        omega
      have hge : k + 1 ≤ G.dist u (q.getVert k) := by
        have h1 : G.dist u v ≤ G.dist u (q.getVert k) + G.dist (q.getVert k) v :=
          dist_triangle_of_reachable_right ⟨q.drop k⟩
        have h2 : G.dist u v = q.length + 1 := by
          have : (Walk.cons hadj q).length = G.dist u v := hp
          simpa using this.symm
        have h3 : q.length = G.dist w v := hq
        omega
      simpa using Nat.le_antisymm hle hge

/-- Characterization of `x ∈ S_G(u, v)` in terms of geodesic intervals: for reachable `u` and `v`,
`x ∈ S_G(u, v)` if and only if `I_G(u, x) ∪ I_G(x, v) = I_G(u, v)`. -/
theorem mem_stressInterval_iff_geodesicInterval_union {G : SimpleGraph V} {u v x : V}
    (huv : G.Reachable u v) :
    x ∈ stressInterval G u v ↔
      geodesicInterval G u x ∪ geodesicInterval G x v = geodesicInterval G u v := by
  constructor
  · intro hx
    have hxI := mem_geodesicInterval_iff_dist.mp
      (stressInterval_subset_geodesicInterval G u v hx)
    obtain ⟨hux, hxv, hduv⟩ := hxI
    apply Set.Subset.antisymm
    · rintro y (hy | hy)
      · obtain ⟨huy, hyx, hdux⟩ := mem_geodesicInterval_iff_dist.mp hy
        refine mem_geodesicInterval_iff_dist.mpr ⟨huy, hyx.trans hxv, ?_⟩
        have h1 : G.dist u v ≤ G.dist u y + G.dist y v :=
          dist_triangle_of_reachable_right (hyx.trans hxv)
        have h2 : G.dist y v ≤ G.dist y x + G.dist x v :=
          dist_triangle_of_reachable_right hxv
        omega
      · obtain ⟨hxy, hyv, hdxv⟩ := mem_geodesicInterval_iff_dist.mp hy
        refine mem_geodesicInterval_iff_dist.mpr ⟨hux.trans hxy, hyv, ?_⟩
        have h1 : G.dist u v ≤ G.dist u y + G.dist y v :=
          dist_triangle_of_reachable_right hyv
        have h2 : G.dist u y ≤ G.dist u x + G.dist x y :=
          dist_triangle_of_reachable_right hxy
        omega
    · intro y hy
      obtain ⟨p, hp, hyp⟩ := mem_geodesicInterval.mp hy
      have hxp : x ∈ p.support := (mem_stressInterval.mp hx).2 p hp
      obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hxp
      have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
      have hyp' : y ∈ (p₁.append p₂).support := hp_eq ▸ hyp
      rw [Walk.mem_support_append_iff] at hyp'
      rcases hyp' with hy₁ | hy₂
      · exact Or.inl ⟨p₁, hp'.of_append_left, hy₁⟩
      · exact Or.inr ⟨p₂, hp'.of_append_right, hy₂⟩
  · intro hun
    have huI : u ∈ geodesicInterval G u v :=
      stressInterval_subset_geodesicInterval G u v (left_mem_stressInterval huv)
    have hu_mem : u ∈ geodesicInterval G u x ∪ geodesicInterval G x v := hun ▸ huI
    have hux : G.Reachable u x := by
      rcases hu_mem with hu₁ | hu₂
      · exact (mem_geodesicInterval_iff_dist.mp hu₁).2.1
      · exact (mem_geodesicInterval_iff_dist.mp hu₂).1.symm
    have hx_self : x ∈ geodesicInterval G u x :=
      mem_geodesicInterval_iff_dist.mpr ⟨hux, Reachable.refl x, by simp⟩
    have hxI : x ∈ geodesicInterval G u v := hun ▸ Or.inl hx_self
    have hduv : G.dist u x + G.dist x v = G.dist u v :=
      (mem_geodesicInterval_iff_dist.mp hxI).2.2
    refine ⟨huv, fun p hp ↦ ?_⟩
    let d := G.dist u x
    let y := p.getVert d
    have hyp : y ∈ p.support := Walk.getVert_mem_support p d
    have hyI : y ∈ geodesicInterval G u v := ⟨p, hp, hyp⟩
    have hlen : d ≤ p.length := by
      have hplen : p.length = G.dist u v := hp
      omega
    have hduy : G.dist u y = G.dist u x := dist_getVert_of_isGeodesic p hp hlen
    have hy_union : y ∈ geodesicInterval G u x ∪ geodesicInterval G x v := hun ▸ hyI
    rcases hy_union with hy₁ | hy₂
    · obtain ⟨_, hyx, hdux⟩ := mem_geodesicInterval_iff_dist.mp hy₁
      have hdyx : G.dist y x = 0 := by omega
      have hy_eq_x : y = x := hyx.dist_eq_zero_iff.mp hdyx
      exact hy_eq_x ▸ hyp
    · obtain ⟨hxy, _, hdxv⟩ := mem_geodesicInterval_iff_dist.mp hy₂
      have hduyv : G.dist u y + G.dist y v = G.dist u v :=
        (mem_geodesicInterval_iff_dist.mp hyI).2.2
      have hdxy : G.dist x y = 0 := by omega
      have hx_eq_y : x = y := hxy.dist_eq_zero_iff.mp hdxy
      exact hx_eq_y ▸ hyp

end CutVertexCharacterization

/-! ### 4. s-Trivial Graphs and Graph Operations -/

section STrivial

variable {V W : Type*}

/-- A simple graph `G` is **`s`-trivial** if `S_G(u, v) ⊆ {u, v}` for all `u, v : V`. -/
def IsStressTrivial (G : SimpleGraph V) : Prop :=
  ∀ u v : V, stressInterval G u v ⊆ {u, v}

/-- Definitional unfolding of `IsStressTrivial`. -/
lemma isStressTrivial_def (G : SimpleGraph V) :
    IsStressTrivial G = (∀ u v : V, stressInterval G u v ⊆ {u, v}) := rfl

/-- Logical characterization of `IsStressTrivial`. -/
@[simp, grind =]
lemma isStressTrivial_iff {G : SimpleGraph V} :
    IsStressTrivial G ↔ ∀ u v : V, stressInterval G u v ⊆ {u, v} := Iff.rfl

/-- Equivalence of `s`-triviality with the existence of two internally disjoint shortest paths
between every nonadjacent reachable pair and two distinct shortest paths between every pair at
distance `2`. -/
theorem isStressTrivial_tfae [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      IsStressTrivial G,
      ∀ u v : V, u ≠ v → ¬G.Adj u v → G.Reachable u v →
        ∃ p q : G.Walk u v, p.IsGeodesic ∧ q.IsGeodesic ∧ p ≠ q ∧ p.InternallyDisjoint q,
      ∀ u v : V, G.Reachable u v → G.dist u v = 2 →
        ∃ p q : G.Walk u v, p.IsGeodesic ∧ q.IsGeodesic ∧ p ≠ q
    ] := by
  tfae_have 1 → 2 := by
    intro h0 u v huv hnadj hreach
    have hS : stressInterval G u v = {u, v} := by
      apply Set.Subset.antisymm (h0 u v)
      rintro x (rfl | rfl)
      · exact left_mem_stressInterval hreach
      · exact right_mem_stressInterval hreach
    exact ((stressInterval_eq_pair_iff_of_reachable hreach huv).mp hS).resolve_left hnadj
  tfae_have 2 → 3 := by
    intro h1 u v hreach hdist
    have huv : u ≠ v := fun h ↦ by subst h; simp at hdist
    have hnadj : ¬G.Adj u v := fun hadj ↦ by
      rw [G.dist_eq_one_iff_adj.mpr hadj] at hdist
      omega
    obtain ⟨p, q, hp, hq, hpq, _⟩ := h1 u v huv hnadj hreach
    exact ⟨p, q, hp, hq, hpq⟩
  tfae_have 3 → 1 := by
    intro h2 u v x hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    obtain ⟨hxu, hxv⟩ := hnot
    obtain ⟨huv, hx_all⟩ := mem_stressInterval.mp hx
    obtain ⟨g, hg⟩ := huv.exists_walk_length_eq_dist
    obtain ⟨p₁, p₂, hg_eq⟩ := Walk.mem_support_iff_exists_append.mp (hx_all g hg)
    have hg' : (p₁.append p₂).IsGeodesic := hg_eq ▸ hg
    cases p₁ using Walk.concatRec with
    | Hnil => exact hxu rfl
    | @Hconcat u' z₁ x' p₁' hadj₁ =>
      cases p₂ with
      | nil => exact hxv rfl
      | @cons _ z₂ _ hadj₂ p₂' =>
        let s : G.Walk z₁ z₂ := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
        have hg_split :
            p₁'.append (s.append p₂') = (p₁'.concat hadj₁).append (Walk.cons hadj₂ p₂') := by
          rw [Walk.concat_append]
          rfl
        have hs_geo : s.IsGeodesic := by
          have hsub : s.IsSubwalk (p₁'.append (s.append p₂')) :=
            (Walk.isSubwalk_of_append_left rfl).trans (Walk.isSubwalk_of_append_right rfl)
          exact (hg_split ▸ hg').of_isSubwalk hsub
        have hs_dist : G.dist z₁ z₂ = 2 := by
          have : s.length = G.dist z₁ z₂ := hs_geo
          simpa [s] using this.symm
        obtain ⟨r₁, r₂, hr₁, hr₂, hr₁₂⟩ := h2 z₁ z₂ ⟨s⟩ hs_dist
        have hex_r : ∃ r : G.Walk z₁ z₂, r.IsGeodesic ∧ r ≠ s := by
          by_cases h1s : r₁ = s
          · exact ⟨r₂, hr₂, fun h2s ↦ hr₁₂ (h1s.trans h2s.symm)⟩
          · exact ⟨r₁, hr₁, h1s⟩
        obtain ⟨r, hr_geo, hrs⟩ := hex_r
        have hr_len : r.length = 2 := by
          have : r.length = G.dist z₁ z₂ := hr_geo
          omega
        cases r with
        | nil => simp at hr_len
        | @cons _ w _ hw₁ r' =>
          cases r' with
          | nil => simp at hr_len
          | @cons _ z₂' _ hw₂ r'' =>
            cases r'' with
            | cons _ _ => simp at hr_len
            | nil =>
              have hwx : w ≠ x := fun hwx ↦ by
                subst hwx
                exact hrs rfl
              let g' : G.Walk u v :=
                p₁'.append ((Walk.cons hw₁ (Walk.cons hw₂ Walk.nil)).append p₂')
              have hg'_geo : g'.IsGeodesic := by
                change g'.length = G.dist u v
                have hglen : (p₁'.append (s.append p₂')).length = G.dist u v := hg_split ▸ hg'
                simpa [g', s] using hglen
              have hx_in_g' : x ∈ g'.support := hx_all g' hg'_geo
              have hnodup : (p₁'.append (s.append p₂')).support.Nodup :=
                (hg_split ▸ hg').isPath.support_nodup
              rw [Walk.support_append, List.nodup_append'] at hnodup
              have hx_not_p₁' : x ∉ p₁'.support := fun hx₁ ↦
                hnodup.2.2 hx₁ (by simp [s])
              have hx_not_p₂' : x ∉ p₂'.support := by
                intro hx₂
                have hnodup₂ : (s.append p₂').support.Nodup :=
                  ((hg_split ▸ hg').of_isSubwalk
                    (Walk.isSubwalk_of_append_right rfl)).isPath.support_nodup
                rw [Walk.support_append, List.nodup_append'] at hnodup₂
                by_cases hxz₂ : x = z₂
                · subst hxz₂; exact hadj₂.ne rfl
                · have hx_tail : x ∈ p₂'.support.tail :=
                    (List.mem_cons.mp (by simpa using hx₂)).resolve_left hxz₂
                  exact hnodup₂.2.2 (by simp [s]) hx_tail
              simp only [g', Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hx_in_g'
              rcases hx_in_g' with hx₁ | (rfl | rfl | rfl) | hx₂
              · exact hx_not_p₁' hx₁
              · exact hadj₁.ne rfl
              · exact hwx rfl
              · exact hadj₂.ne rfl
              · exact hx_not_p₂' hx₂
  tfae_finish

/-- Every complete graph `(⊤ : SimpleGraph V)` is `s`-trivial. -/
theorem isStressTrivial_top (V : Type*) : IsStressTrivial (⊤ : SimpleGraph V) := by
  intro u v x hx
  by_cases huv : u = v
  · subst huv; simpa using hx
  · have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    rw [stressInterval_of_adj hadj] at hx
    exact hx

/-- Every complete graph `completeGraph V` is `s`-trivial. -/
theorem isStressTrivial_completeGraph (V : Type*) : IsStressTrivial (completeGraph V) :=
  isStressTrivial_top V

/-- The `4`-cycle `cycleGraph 4` is `s`-trivial. -/
theorem isStressTrivial_cycleGraph_four : IsStressTrivial (cycleGraph 4) := by
  intro u v x hx
  by_cases huv : u = v
  · subst huv; simpa using hx
  · by_cases hadj : (cycleGraph 4).Adj u v
    · rw [stressInterval_of_adj hadj] at hx
      exact hx
    · have hcase :
          (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
        fin_cases u <;> fin_cases v
        all_goals first
          | exact absurd rfl huv
          | exact absurd (by decide) hadj
          | simp
      have h02 : stressInterval (cycleGraph 4) 0 2 ⊆ {0, 2} := by
        intro z ⟨_, hz⟩
        let p : (cycleGraph 4).Walk 0 2 :=
          Walk.cons (u := 0) (v := 1) (w := 2) (by decide) (Walk.cons (by decide) Walk.nil)
        let q : (cycleGraph 4).Walk 0 2 :=
          Walk.cons (u := 0) (v := 3) (w := 2) (by decide) (Walk.cons (by decide) Walk.nil)
        have hreach02 : (cycleGraph 4).Reachable 0 2 := ⟨p⟩
        have hdist02 : (cycleGraph 4).dist 0 2 = 2 := by
          apply le_antisymm
          · simpa [p] using dist_le p
          · have hne0 : (cycleGraph 4).dist 0 2 ≠ 0 := fun h ↦
              absurd (hreach02.dist_eq_zero_iff.mp h) (by decide)
            have hne1 : (cycleGraph 4).dist 0 2 ≠ 1 := fun h ↦
              absurd ((cycleGraph 4).dist_eq_one_iff_adj.mp h) (by decide)
            omega
        have hzp := hz p (by simp [Walk.isGeodesic_iff, p, hdist02])
        have hzq := hz q (by simp [Walk.isGeodesic_iff, q, hdist02])
        simp only [p, q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzp hzq
        fin_cases z <;> simp_all
      have h13 : stressInterval (cycleGraph 4) 1 3 ⊆ {1, 3} := by
        intro z ⟨_, hz⟩
        let p : (cycleGraph 4).Walk 1 3 :=
          Walk.cons (u := 1) (v := 0) (w := 3) (by decide) (Walk.cons (by decide) Walk.nil)
        let q : (cycleGraph 4).Walk 1 3 :=
          Walk.cons (u := 1) (v := 2) (w := 3) (by decide) (Walk.cons (by decide) Walk.nil)
        have hreach13 : (cycleGraph 4).Reachable 1 3 := ⟨p⟩
        have hdist13 : (cycleGraph 4).dist 1 3 = 2 := by
          apply le_antisymm
          · simpa [p] using dist_le p
          · have hne0 : (cycleGraph 4).dist 1 3 ≠ 0 := fun h ↦
              absurd (hreach13.dist_eq_zero_iff.mp h) (by decide)
            have hne1 : (cycleGraph 4).dist 1 3 ≠ 1 := fun h ↦
              absurd ((cycleGraph 4).dist_eq_one_iff_adj.mp h) (by decide)
            omega
        have hzp := hz p (by simp [Walk.isGeodesic_iff, p, hdist13])
        have hzq := hz q (by simp [Walk.isGeodesic_iff, q, hdist13])
        simp only [p, q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzp hzq
        fin_cases z <;> simp_all
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h02 hx
      · rw [stressInterval_comm] at hx
        simpa [Set.pair_comm] using h02 hx
      · exact h13 hx
      · rw [stressInterval_comm] at hx
        simpa [Set.pair_comm] using h13 hx

private def twoStepWalk {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.Walk a c :=
  Walk.cons hab (Walk.cons hbc Walk.nil)

/-- The join `G.join H` of any two nontrivial finite simple graphs is `s`-trivial. -/
theorem isStressTrivial_join [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W) : IsStressTrivial (G.join H) := by
  rw [((isStressTrivial_tfae (G.join H)).out 1 3 : IsStressTrivial (G.join H) ↔ _)]
  intro x y _ hdist
  rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
  · obtain ⟨w₁, w₂, hw12⟩ := exists_pair_ne W
    let p := twoStepWalk (join_adj_inl_inr (G := G) (H := H) u₁ w₁) (join_adj_inr_inl w₁ u₂)
    let q := twoStepWalk (join_adj_inl_inr (G := G) (H := H) u₁ w₂) (join_adj_inr_inl w₂ u₂)
    refine ⟨p, q, by simp [Walk.isGeodesic_iff, p, twoStepWalk, hdist],
      by simp [Walk.isGeodesic_iff, q, twoStepWalk, hdist], fun hpq ↦ ?_⟩
    have hmem : (Sum.inr w₁ : V ⊕ W) ∈ q.support := hpq ▸ (by simp [p, twoStepWalk])
    simp only [q, twoStepWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, false_or, Sum.inr.injEq, reduceCtorEq] at hmem
    exact hw12 hmem
  · have h1 : (G.join H).dist (Sum.inl u₁) (Sum.inr w₂) = 1 :=
      (G.join H).dist_eq_one_iff_adj.mpr (join_adj_inl_inr u₁ w₂)
    omega
  · have h1 : (G.join H).dist (Sum.inr w₁) (Sum.inl u₂) = 1 :=
      (G.join H).dist_eq_one_iff_adj.mpr (join_adj_inr_inl w₁ u₂)
    omega
  · obtain ⟨u₁, u₂, hu12⟩ := exists_pair_ne V
    let p := twoStepWalk (join_adj_inr_inl (G := G) (H := H) w₁ u₁) (join_adj_inl_inr u₁ w₂)
    let q := twoStepWalk (join_adj_inr_inl (G := G) (H := H) w₁ u₂) (join_adj_inl_inr u₂ w₂)
    refine ⟨p, q, by simp [Walk.isGeodesic_iff, p, twoStepWalk, hdist],
      by simp [Walk.isGeodesic_iff, q, twoStepWalk, hdist], fun hpq ↦ ?_⟩
    have hmem : (Sum.inl u₁ : V ⊕ W) ∈ q.support := hpq ▸ (by simp [p, twoStepWalk])
    simp only [q, twoStepWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, false_or, Sum.inl.injEq, reduceCtorEq] at hmem
    exact hu12 hmem

/-- The lexicographic product `G.subst (fun _ : V ↦ H)` of a finite simple graph `G` without
isolated vertices and a nontrivial finite simple graph `H` is `s`-trivial. -/
theorem isStressTrivial_subst [Finite V] [Finite W] [Nontrivial W] {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (H : SimpleGraph W) :
    IsStressTrivial (G.subst fun _ : V ↦ H) := by
  rw [((isStressTrivial_tfae (G.subst fun _ : V ↦ H)).out 1 3 :
    IsStressTrivial (G.subst fun _ : V ↦ H) ↔ _)]
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ hreach hdist
  have hnadj : ¬(G.subst fun _ : V ↦ H).Adj ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ := fun hadj ↦ by
    have h1 : (G.subst fun _ : V ↦ H).dist ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ = 1 :=
      (G.subst fun _ : V ↦ H).dist_eq_one_iff_adj.mpr hadj
    omega
  obtain ⟨w'₁, w'₂, hw12⟩ := exists_pair_ne W
  by_cases hu : u₁ = u₂
  · subst hu
    obtain ⟨u', hu'⟩ := hG u₁
    have h1₁ : (G.subst fun _ : V ↦ H).Adj ⟨u₁, w₁⟩ ⟨u', w'₁⟩ :=
      (subst_adj_mk_of_ne hu'.ne).mpr hu'
    have h2₁ : (G.subst fun _ : V ↦ H).Adj ⟨u', w'₁⟩ ⟨u₁, w₂⟩ :=
      (subst_adj_mk_of_ne hu'.ne.symm).mpr hu'.symm
    have h1₂ : (G.subst fun _ : V ↦ H).Adj ⟨u₁, w₁⟩ ⟨u', w'₂⟩ :=
      (subst_adj_mk_of_ne hu'.ne).mpr hu'
    have h2₂ : (G.subst fun _ : V ↦ H).Adj ⟨u', w'₂⟩ ⟨u₁, w₂⟩ :=
      (subst_adj_mk_of_ne hu'.ne.symm).mpr hu'.symm
    let p := twoStepWalk h1₁ h2₁
    let q := twoStepWalk h1₂ h2₂
    refine ⟨p, q, by simp [Walk.isGeodesic_iff, p, twoStepWalk, hdist],
      by simp [Walk.isGeodesic_iff, q, twoStepWalk, hdist], fun hpq ↦ ?_⟩
    have hmem : (⟨u', w'₁⟩ : Σ _ : V, W) ∈ q.support := hpq ▸ (by simp [p, twoStepWalk])
    simp only [q, twoStepWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sigma.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · exact hu'.ne rfl
    · exact hw12 (eq_of_heq h)
    · exact hu'.ne rfl
  · obtain ⟨g, hg⟩ := hreach.exists_walk_length_eq_dist
    have hg_len : g.length = 2 := hg.trans hdist
    cases g with
    | nil => simp at hg_len
    | @cons _ z _ hxz g' =>
      cases g' with
      | nil => simp at hg_len
      | @cons _ _ _ hzy g'' =>
        cases g'' with
        | cons _ _ => simp at hg_len
        | nil =>
          rcases z with ⟨u', w'⟩
          have hu'1 : u' ≠ u₁ := by
            rintro rfl
            rw [subst_adj_mk_of_ne hu] at hzy
            exact hnadj ((subst_adj_mk_of_ne hu).mpr hzy)
          have hu'2 : u' ≠ u₂ := by
            rintro rfl
            rw [subst_adj_mk_of_ne hu] at hxz
            exact hnadj ((subst_adj_mk_of_ne hu).mpr hxz)
          have hadj1 : G.Adj u₁ u' := (subst_adj_mk_of_ne hu'1.symm).mp hxz
          have hadj2 : G.Adj u' u₂ := (subst_adj_mk_of_ne hu'2).mp hzy
          have h1₁ : (G.subst fun _ : V ↦ H).Adj ⟨u₁, w₁⟩ ⟨u', w'₁⟩ :=
            (subst_adj_mk_of_ne hu'1.symm).mpr hadj1
          have h2₁ : (G.subst fun _ : V ↦ H).Adj ⟨u', w'₁⟩ ⟨u₂, w₂⟩ :=
            (subst_adj_mk_of_ne hu'2).mpr hadj2
          have h1₂ : (G.subst fun _ : V ↦ H).Adj ⟨u₁, w₁⟩ ⟨u', w'₂⟩ :=
            (subst_adj_mk_of_ne hu'1.symm).mpr hadj1
          have h2₂ : (G.subst fun _ : V ↦ H).Adj ⟨u', w'₂⟩ ⟨u₂, w₂⟩ :=
            (subst_adj_mk_of_ne hu'2).mpr hadj2
          let p := twoStepWalk h1₁ h2₁
          let q := twoStepWalk h1₂ h2₂
          refine ⟨p, q, by simp [Walk.isGeodesic_iff, p, twoStepWalk, hdist],
            by simp [Walk.isGeodesic_iff, q, twoStepWalk, hdist], fun hpq ↦ ?_⟩
          have hmem : (⟨u', w'₁⟩ : Σ _ : V, W) ∈ q.support := hpq ▸ (by simp [p, twoStepWalk])
          simp only [q, twoStepWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, Sigma.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
          · exact hu'1 rfl
          · exact hw12 (eq_of_heq h)
          · exact hu'2 rfl

end STrivial

end Papers.arxiv_2502_09153
