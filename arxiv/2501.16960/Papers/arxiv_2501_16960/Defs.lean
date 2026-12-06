module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijo S. Anand, Manoj Changat, Mitre C.
   Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla, "Partitions and covers in $\Delta$
   convexity", arXiv:2501.16960v2, https://arxiv.org/abs/2501.16960. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card

/-!
# Delta-Convexity, Covers, Partitions, and Hull Numbers

This module formalizes the foundational definitions and basic structural properties of
$\Delta$-convexity on simple graphs (`SimpleGraph V`), including the $\Delta$-interval operator,
$\Delta$-convex sets, $\Delta$-convex hulls, $\Delta$-hull sets and the $\Delta$-hull number,
$\Delta$-extreme vertices, $\Delta$-convex $p$-covers and $p$-partitions, and the $\Delta$-convex
cover and partition numbers $\Phi_c(G)$ and $\Theta_c(G)$.

## Main declarations

- `Papers.arxiv_2501_16960.deltaInterval`: the $\Delta$-interval $[S]$ of a vertex subset `S`.
- `Papers.arxiv_2501_16960.IsDeltaConvex`: predicate that $[S] = S$.
- `Papers.arxiv_2501_16960.deltaHull`: the $\Delta$-convex hull $\langle S \rangle$ of `S`.
- `Papers.arxiv_2501_16960.IsDeltaHullSet`, `Papers.arxiv_2501_16960.deltaHullNum`:
  $\Delta$-hull sets and the $\Delta$-hull number $h(G)$.
- `Papers.arxiv_2501_16960.IsDeltaExtreme`: $\Delta$-extreme vertices ($V(G) \setminus \{v\}$ is
  $\Delta$-convex, equivalently $v$ lies in no triangle of $G$).
- `Papers.arxiv_2501_16960.IsDeltaConvexCover`,
  `Papers.arxiv_2501_16960.IsDeltaConvexPartition`: $\Delta$-convex $p$-covers and
  $p$-partitions of $V(G)$.
- `Papers.arxiv_2501_16960.deltaCoverNum`, `Papers.arxiv_2501_16960.deltaPartitionNum`:
  the $\Delta$-convex cover number $\Phi_c(G)$ and partition number $\Theta_c(G)$, together with
  bounds against the chromatic number $\chi(G)$ and exact values on complete graphs.

## Source correspondence

- `partition.tex` (`arXiv:2501.16960v2`, Abstract & Section 1, lines 84–205; Section 3, line 386):
  - Abstract & Section 1 (lines 84–104, 179–184): `deltaInterval`, `IsDeltaConvex`,
    `deltaHull`, `IsDeltaConvexCover`, `IsDeltaConvexPartition`, `deltaCoverNum`,
    `deltaPartitionNum`.
  - Section 1 (lines 185–204): standing assumption (`ne_bot_of_connected_nontrivial`),
    `IsDeltaExtreme`, `isDeltaExtreme_iff_not_mem_triangle`,
    `deltaCoverNum_eq_two_of_isDeltaExtreme`, `deltaPartitionNum_eq_two_of_isDeltaExtreme`,
    `IsDeltaHullSet`, `deltaHullNum`, `deltaPartitionNum_le_of_colorable`,
    `deltaPartitionNum_le_chromaticNumber`.
  - Section 3 (line 386): `deltaCoverNum_top`, `deltaPartitionNum_top`.

## Formalization notes

- Section 1 (`partition.tex`, line 185) introduces the standing assumption of connected graphs of
  order at least $3$, which implies `G ≠ ⊥` (`ne_bot_of_connected_nontrivial`). Because
  $\Phi_c(G)$ and $\Theta_c(G)$ are defined over $p \ge 2$, the chromatic-number bounds
  `deltaPartitionNum_le_chromaticNumber` and `deltaCoverNum_le_chromaticNumber` hold for all
  graphs with `G ≠ ⊥` (strictly more general than the standing assumption), and fail precisely on
  edgeless graphs (`edgeless_two_chromatic_counterexample`, where $\chi(\overline{K}_2) = 1 < 2$).
-/

public section

namespace Papers.arxiv_2501_16960

open Function

section IntervalAndConvexity

variable {V W : Type*}

/-! ### Delta-intervals and Delta-convex sets -/

/-- The $\Delta$-interval $[S]$ of a vertex subset `S` in a simple graph `G`, consisting of `S`
together with every vertex `w` that forms a triangle in `G` with two vertices of `S`. -/
def deltaInterval (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ {w : V | ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w}

/-- Definitional expansion of `deltaInterval`. -/
theorem deltaInterval_def (G : SimpleGraph V) (S : Set V) :
    deltaInterval G S =
      S ∪ {w : V | ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w} := by rfl

@[simp, grind =]
theorem mem_deltaInterval_iff {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ deltaInterval G S ↔
      w ∈ S ∨ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by rfl

/-- Every vertex set `S` is contained in its $\Delta$-interval `deltaInterval G S`. -/
theorem subset_deltaInterval (G : SimpleGraph V) (S : Set V) : S ⊆ deltaInterval G S :=
  Set.subset_union_left

/-- Monotonicity of `deltaInterval` with respect to set inclusion. -/
theorem deltaInterval_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    deltaInterval G S ⊆ deltaInterval G T := by
  intro w hw
  rw [mem_deltaInterval_iff] at hw ⊢
  rcases hw with hw | ⟨u, hu, v, hv, huv, huw, hvw⟩
  · exact Or.inl (hST hw)
  · exact Or.inr ⟨u, hST hu, v, hST hv, huv, huw, hvw⟩

/-- The $\Delta$-interval of the empty set is empty. -/
@[simp] theorem deltaInterval_empty (G : SimpleGraph V) : deltaInterval G ∅ = ∅ := by
  ext w; simp

/-- The $\Delta$-interval of any singleton set `{x}` is `{x}`. -/
@[simp] theorem deltaInterval_singleton (G : SimpleGraph V) (x : V) :
    deltaInterval G {x} = {x} := by
  ext w
  simp only [mem_deltaInterval_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun h ↦ h.elim id fun hAdj ↦ False.elim (hAdj.1.ne rfl), Or.inl⟩

/-- The $\Delta$-interval of `Set.univ` is `Set.univ`. -/
@[simp] theorem deltaInterval_univ (G : SimpleGraph V) :
    deltaInterval G Set.univ = Set.univ := by
  ext w; simp

/-- Image of `deltaInterval` under a graph isomorphism `e : G ≃g H`. -/
theorem deltaInterval_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    deltaInterval H (e '' S) = e '' deltaInterval G S := by
  ext w'
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, huw, hvw⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · refine ⟨e.symm w', Or.inr ⟨u, hu, v, hv, e.map_adj_iff.mp huv, ?_, ?_⟩,
        e.apply_symm_apply w'⟩
      · rwa [← e.map_adj_iff, e.apply_symm_apply]
      · rwa [← e.map_adj_iff, e.apply_symm_apply]
  · rintro ⟨w, hw | ⟨u, hu, v, hv, huv, huw, hvw⟩, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩,
        e.map_adj_iff.mpr huv, e.map_adj_iff.mpr huw, e.map_adj_iff.mpr hvw⟩

/-- A subset `S` of vertices in `G` is $\Delta$-convex if `deltaInterval G S = S`. -/
def IsDeltaConvex (G : SimpleGraph V) (S : Set V) : Prop := deltaInterval G S = S

/-- Definitional expansion of `IsDeltaConvex`. -/
theorem isDeltaConvex_def (G : SimpleGraph V) (S : Set V) :
    IsDeltaConvex G S = (deltaInterval G S = S) := by rfl

@[simp, grind =]
theorem isDeltaConvex_iff {G : SimpleGraph V} {S : Set V} :
    IsDeltaConvex G S ↔ deltaInterval G S = S := by rfl

/-- A set `S` is $\Delta$-convex in `G` if and only if every vertex forming a triangle with two
vertices of `S` belongs to `S`. -/
theorem isDeltaConvex_iff_forall_triangle {G : SimpleGraph V} {S : Set V} :
    IsDeltaConvex G S ↔
      ∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → G.Adj u v → G.Adj u w → G.Adj v w → w ∈ S := by
  rw [isDeltaConvex_iff]
  refine ⟨fun h u v w hu hv huv huw hvw ↦ ?_,
    fun h ↦ Set.Subset.antisymm ?_ (subset_deltaInterval G S)⟩
  · rw [← h, mem_deltaInterval_iff]
    exact Or.inr ⟨u, hu, v, hv, huv, huw, hvw⟩
  · rintro w (hw | ⟨u, hu, v, hv, huv, huw, hvw⟩)
    · exact hw
    · exact h hu hv huv huw hvw

/-- The empty vertex set is $\Delta$-convex in every simple graph. -/
theorem isDeltaConvex_empty (G : SimpleGraph V) : IsDeltaConvex G ∅ := by simp

/-- Every singleton vertex set `{x}` is $\Delta$-convex in every simple graph. -/
theorem isDeltaConvex_singleton (G : SimpleGraph V) (x : V) : IsDeltaConvex G {x} := by simp

/-- The full vertex set `Set.univ` is $\Delta$-convex in every simple graph. -/
theorem isDeltaConvex_univ (G : SimpleGraph V) : IsDeltaConvex G Set.univ := by simp

/-- Binary intersection of $\Delta$-convex sets is $\Delta$-convex. -/
theorem IsDeltaConvex.inter {G : SimpleGraph V} {S T : Set V}
    (hS : IsDeltaConvex G S) (hT : IsDeltaConvex G T) : IsDeltaConvex G (S ∩ T) := by
  rw [isDeltaConvex_iff_forall_triangle] at hS hT ⊢
  exact fun u v w hu hv huv huw hvw ↦ ⟨hS hu.1 hv.1 huv huw hvw, hT hu.2 hv.2 huv huw hvw⟩

/-- Arbitrary set intersection of $\Delta$-convex sets is $\Delta$-convex. -/
theorem IsDeltaConvex.sInter {G : SimpleGraph V} {𝒞 : Set (Set V)}
    (h𝒞 : ∀ S ∈ 𝒞, IsDeltaConvex G S) : IsDeltaConvex G (⋂₀ 𝒞) := by
  rw [isDeltaConvex_iff_forall_triangle]
  intro u v w hu hv huv huw hvw S hS
  exact isDeltaConvex_iff_forall_triangle.mp (h𝒞 S hS) (hu S hS) (hv S hS) huv huw hvw

/-- Indexed intersection of $\Delta$-convex sets is $\Delta$-convex. -/
theorem IsDeltaConvex.iInter {ι : Sort*} {G : SimpleGraph V} {f : ι → Set V}
    (hf : ∀ i, IsDeltaConvex G (f i)) : IsDeltaConvex G (⋂ i, f i) := by
  rw [isDeltaConvex_iff_forall_triangle]
  intro u v w hu hv huv huw hvw
  rw [Set.mem_iInter] at hu hv ⊢
  exact fun i ↦ isDeltaConvex_iff_forall_triangle.mp (hf i) (hu i) (hv i) huv huw hvw

/-- Every independent set in `G` is $\Delta$-convex. -/
theorem isDeltaConvex_of_isIndepSet {G : SimpleGraph V} {S : Set V} (hS : G.IsIndepSet S) :
    IsDeltaConvex G S := by
  rw [isDeltaConvex_iff_forall_triangle]
  exact fun u v _ hu hv huv _ _ ↦ False.elim (hS hu hv huv.ne huv)

/-- Graph isomorphisms preserve and reflect $\Delta$-convexity. -/
theorem isDeltaConvex_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V} :
    IsDeltaConvex G S ↔ IsDeltaConvex H (e '' S) := by
  rw [isDeltaConvex_iff, isDeltaConvex_iff, deltaInterval_image_iso,
    Set.image_eq_image e.injective]

/-- In a complete graph `⊤`, a vertex subset is $\Delta$-convex if and only if it is `Set.univ` or
subsingleton. -/
theorem isDeltaConvex_top_iff {S : Set V} :
    IsDeltaConvex (⊤ : SimpleGraph V) S ↔ S = Set.univ ∨ S.Subsingleton := by
  constructor
  · intro hS
    by_cases hsub : S.Subsingleton
    · exact Or.inr hsub
    · left
      rcases Set.not_subsingleton_iff.mp hsub with ⟨u, hu, v, hv, huv⟩
      ext w
      simp only [Set.mem_univ, iff_true]
      by_cases hwu : w = u
      · exact hwu ▸ hu
      · by_cases hwv : w = v
        · exact hwv ▸ hv
        · exact isDeltaConvex_iff_forall_triangle.mp hS hu hv huv (Ne.symm hwu) (Ne.symm hwv)
  · rintro (rfl | hsub)
    · exact isDeltaConvex_univ _
    · rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · exact isDeltaConvex_empty _
      · exact isDeltaConvex_singleton _ x

end IntervalAndConvexity

section HullAndExtreme

variable {V W : Type*}

/-! ### Delta-convex hulls, hull numbers, and Delta-extreme vertices -/

/-- The $\Delta$-convex hull $\langle S \rangle$ of `S` in `G`, defined as the intersection of all
$\Delta$-convex sets containing `S`. -/
def deltaHull (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋂₀ {T : Set V | S ⊆ T ∧ IsDeltaConvex G T}

/-- Definitional expansion of `deltaHull`. -/
theorem deltaHull_def (G : SimpleGraph V) (S : Set V) :
    deltaHull G S = ⋂₀ {T : Set V | S ⊆ T ∧ IsDeltaConvex G T} := by rfl

/-- Membership in `deltaHull G S` holds iff the vertex belongs to every $\Delta$-convex superset
of `S`. -/
theorem mem_deltaHull_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ deltaHull G S ↔ ∀ T : Set V, S ⊆ T → IsDeltaConvex G T → v ∈ T := by
  simp [deltaHull_def]

/-- Every vertex subset is contained in its $\Delta$-convex hull. -/
theorem subset_deltaHull (G : SimpleGraph V) (S : Set V) : S ⊆ deltaHull G S :=
  fun _ hv _ ⟨hST, _⟩ ↦ hST hv

/-- The $\Delta$-convex hull of any set is $\Delta$-convex. -/
theorem isDeltaConvex_deltaHull (G : SimpleGraph V) (S : Set V) :
    IsDeltaConvex G (deltaHull G S) :=
  IsDeltaConvex.sInter (fun _ hT ↦ hT.2)

/-- Minimality of `deltaHull G S` among $\Delta$-convex sets containing `S`. -/
theorem deltaHull_minimal {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) (hT : IsDeltaConvex G T) : deltaHull G S ⊆ T :=
  Set.sInter_subset_of_mem ⟨hST, hT⟩

/-- Monotonicity of `deltaHull` with respect to set inclusion. -/
theorem deltaHull_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    deltaHull G S ⊆ deltaHull G T :=
  deltaHull_minimal (hST.trans (subset_deltaHull G T)) (isDeltaConvex_deltaHull G T)

/-- A $\Delta$-convex set equals its own $\Delta$-convex hull. -/
theorem IsDeltaConvex.deltaHull_eq {G : SimpleGraph V} {S : Set V} (hS : IsDeltaConvex G S) :
    deltaHull G S = S :=
  Set.Subset.antisymm (deltaHull_minimal subset_rfl hS) (subset_deltaHull G S)

/-- Idempotence of the $\Delta$-convex hull operator. -/
@[simp] theorem deltaHull_deltaHull (G : SimpleGraph V) (S : Set V) :
    deltaHull G (deltaHull G S) = deltaHull G S :=
  (isDeltaConvex_deltaHull G S).deltaHull_eq

@[simp] theorem deltaHull_empty (G : SimpleGraph V) : deltaHull G ∅ = ∅ :=
  (isDeltaConvex_empty G).deltaHull_eq

@[simp] theorem deltaHull_singleton (G : SimpleGraph V) (x : V) : deltaHull G {x} = {x} :=
  (isDeltaConvex_singleton G x).deltaHull_eq

@[simp] theorem deltaHull_univ (G : SimpleGraph V) : deltaHull G Set.univ = Set.univ :=
  (isDeltaConvex_univ G).deltaHull_eq

/-- The $\Delta$-interval of `S` is always contained in the $\Delta$-convex hull of `S`. -/
theorem deltaInterval_subset_deltaHull (G : SimpleGraph V) (S : Set V) :
    deltaInterval G S ⊆ deltaHull G S := by
  have h := deltaInterval_mono (G := G) (subset_deltaHull G S)
  rwa [isDeltaConvex_iff.mp (isDeltaConvex_deltaHull G S)] at h

/-- Sandwich equality for `deltaHull`: if `S ⊆ T ⊆ deltaHull G S`, then `T` and `S` have the same
$\Delta$-convex hull. -/
theorem deltaHull_eq_of_subset_of_subset {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) (hTh : T ⊆ deltaHull G S) : deltaHull G T = deltaHull G S :=
  Set.Subset.antisymm
    ((deltaHull_mono hTh).trans (deltaHull_deltaHull G S).subset) (deltaHull_mono hST)

/-- Image of `deltaHull` under a graph isomorphism `e : G ≃g H`. -/
theorem deltaHull_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    deltaHull H (e '' S) = e '' deltaHull G S := by
  refine Set.Subset.antisymm ?_ ?_
  · exact deltaHull_minimal (Set.image_mono (subset_deltaHull G S))
      ((isDeltaConvex_iso_iff e).mp (isDeltaConvex_deltaHull G S))
  · rintro _ ⟨v, hv, rfl⟩
    have hsub : S ⊆ e ⁻¹' deltaHull H (e '' S) := fun x hx ↦
      subset_deltaHull H (e '' S) ⟨x, hx, rfl⟩
    have hconv : IsDeltaConvex G (e ⁻¹' deltaHull H (e '' S)) := by
      rw [isDeltaConvex_iso_iff e, Set.image_preimage_eq _ e.surjective]
      exact isDeltaConvex_deltaHull H (e '' S)
    exact deltaHull_minimal hsub hconv hv

/-- A subset `S` is a $\Delta$-hull set of `G` if its $\Delta$-convex hull is `Set.univ`. -/
def IsDeltaHullSet (G : SimpleGraph V) (S : Set V) : Prop := deltaHull G S = Set.univ

/-- Definitional expansion of `IsDeltaHullSet`. -/
theorem isDeltaHullSet_def (G : SimpleGraph V) (S : Set V) :
    IsDeltaHullSet G S = (deltaHull G S = Set.univ) := by rfl

@[simp, grind =]
theorem isDeltaHullSet_iff {G : SimpleGraph V} {S : Set V} :
    IsDeltaHullSet G S ↔ deltaHull G S = Set.univ := by rfl

/-- The full vertex set `Set.univ` is always a $\Delta$-hull set. -/
theorem isDeltaHullSet_univ (G : SimpleGraph V) : IsDeltaHullSet G Set.univ := by simp

/-- Graph isomorphisms preserve and reflect $\Delta$-hull sets. -/
theorem isDeltaHullSet_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V} :
    IsDeltaHullSet G S ↔ IsDeltaHullSet H (e '' S) := by
  rw [isDeltaHullSet_iff, isDeltaHullSet_iff, deltaHull_image_iso]
  refine ⟨fun h ↦ by rw [h, Set.image_univ_of_surjective e.surjective], fun h ↦ ?_⟩
  apply Set.image_injective.mpr e.injective
  rw [h, Set.image_univ_of_surjective e.surjective]

/-- The $\Delta$-hull number $h(G)$ of a simple graph `G`, defined as the minimum cardinality of a
finite $\Delta$-hull set of `G`. -/
noncomputable def deltaHullNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsDeltaHullSet G S}

/-- Definitional expansion of `deltaHullNum`. -/
theorem deltaHullNum_def (G : SimpleGraph V) :
    deltaHullNum G =
      sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsDeltaHullSet G S} := by rfl

/-- Every finite $\Delta$-hull set bounds `deltaHullNum G` from above. -/
theorem IsDeltaHullSet.deltaHullNum_le {G : SimpleGraph V} {S : Set V}
    (hS : IsDeltaHullSet G S) (hfin : S.Finite := by toFinite_tac) :
    deltaHullNum G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hfin, rfl, hS⟩

/-- On a finite vertex type, there exists a $\Delta$-hull set of cardinality `deltaHullNum G`. -/
theorem exists_isDeltaHullSet_ncard_eq_deltaHullNum (G : SimpleGraph V) [Finite V] :
    ∃ S : Set V, S.Finite ∧ S.ncard = deltaHullNum G ∧ IsDeltaHullSet G S := by
  have hne : {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsDeltaHullSet G S}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, Set.finite_univ, rfl, isDeltaHullSet_univ G⟩
  exact Nat.sInf_mem hne

/-- On a finite vertex type, `deltaHullNum G ≤ Nat.card V`. -/
theorem deltaHullNum_le_natCard (G : SimpleGraph V) [Finite V] :
    deltaHullNum G ≤ Nat.card V := by
  simpa [Set.ncard_univ] using (isDeltaHullSet_univ G).deltaHullNum_le

/-- On a finite graph of order at least `2`, the $\Delta$-hull number is at least `2`. -/
theorem two_le_deltaHullNum (G : SimpleGraph V) [Finite V] (hcard : 2 ≤ Nat.card V) :
    2 ≤ deltaHullNum G := by
  rcases exists_isDeltaHullSet_ncard_eq_deltaHullNum G with ⟨S, hfin, hncard, hS⟩
  by_contra hlt
  rw [← hncard] at hlt
  have h01 : S.ncard = 0 ∨ S.ncard = 1 := by omega
  rcases h01 with h0 | h1
  · rw [Set.ncard_eq_zero hfin] at h0
    subst h0
    rw [isDeltaHullSet_iff, deltaHull_empty] at hS
    have hcard0 : Nat.card V = 0 := by rw [← Set.ncard_univ, ← hS, Set.ncard_empty]
    omega
  · rcases Set.ncard_eq_one.mp h1 with ⟨x, rfl⟩
    rw [isDeltaHullSet_iff, deltaHull_singleton] at hS
    have hcard1 : Nat.card V = 1 := by rw [← Set.ncard_univ, ← hS, Set.ncard_singleton]
    omega

/-- Isomorphic graphs have equal $\Delta$-hull numbers. -/
theorem deltaHullNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    deltaHullNum G = deltaHullNum H := by
  rw [deltaHullNum_def, deltaHullNum_def]
  congr 1; ext k
  exact ⟨fun ⟨S, hfin, hnc, hS⟩ ↦
      ⟨e '' S, hfin.image e, (Set.ncard_image_of_injective S e.injective).trans hnc,
        (isDeltaHullSet_iso_iff e).mp hS⟩,
    fun ⟨T, hfin, hnc, hT⟩ ↦
      ⟨e.symm '' T, hfin.image e.symm,
        (Set.ncard_image_of_injective T e.symm.injective).trans hnc,
        (isDeltaHullSet_iso_iff e.symm).mp hT⟩⟩

/-- A vertex `v` in `G` is $\Delta$-extreme if `V \ {v}` (`{v}ᶜ`) is $\Delta$-convex in `G`. -/
def IsDeltaExtreme (G : SimpleGraph V) (v : V) : Prop := IsDeltaConvex G ({v}ᶜ)

/-- Definitional expansion of `IsDeltaExtreme`. -/
theorem isDeltaExtreme_def (G : SimpleGraph V) (v : V) :
    IsDeltaExtreme G v = IsDeltaConvex G ({v}ᶜ) := by rfl

@[simp, grind =]
theorem isDeltaExtreme_iff {G : SimpleGraph V} {v : V} :
    IsDeltaExtreme G v ↔ IsDeltaConvex G ({v}ᶜ) := by rfl

/-- A vertex `v` is $\Delta$-extreme in `G` if and only if `v` does not belong to any triangle of
`G`. -/
theorem isDeltaExtreme_iff_not_mem_triangle {G : SimpleGraph V} {v : V} :
    IsDeltaExtreme G v ↔ ∀ ⦃u w : V⦄, G.Adj v u → G.Adj v w → ¬ G.Adj u w := by
  rw [isDeltaExtreme_iff, isDeltaConvex_iff_forall_triangle]
  refine ⟨fun h u w hvu hvw huw ↦ h hvu.ne.symm hvw.ne.symm huw hvu.symm hvw.symm rfl, ?_⟩
  intro h u w z _ _ huw huz hwz hzv
  subst hzv
  exact h huz.symm hwz.symm huw

/-- Graph isomorphisms preserve and reflect $\Delta$-extreme vertices. -/
theorem isDeltaExtreme_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {v : V} :
    IsDeltaExtreme G v ↔ IsDeltaExtreme H (e v) := by
  rw [isDeltaExtreme_iff_not_mem_triangle, isDeltaExtreme_iff_not_mem_triangle]
  refine ⟨fun h u' w' hvu' hvw' huw' ↦ ?_, fun h u w hvu hvw huw ↦
    h (e.map_adj_iff.mpr hvu) (e.map_adj_iff.mpr hvw) (e.map_adj_iff.mpr huw)⟩
  have h1 : G.Adj v (e.symm u') := by rwa [← e.map_adj_iff, e.apply_symm_apply]
  have h2 : G.Adj v (e.symm w') := by rwa [← e.map_adj_iff, e.apply_symm_apply]
  have h3 : G.Adj (e.symm u') (e.symm w') := by
    rwa [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
  exact h h1 h2 h3

end HullAndExtreme

section CoversAndPartitions

variable {V W : Type*}

/-! ### Delta-convex covers, partitions, cover numbers, and partition numbers -/

/-- A family `V_fam : Fin p → Set V` is a $\Delta$-convex `p`-cover of `G` if every `V_fam i` is
$\Delta$-convex, their union is `Set.univ`, and no `V_fam i` is contained in the union of the
remaining sets `V_fam j` (`j ≠ i`). -/
def IsDeltaConvexCover (G : SimpleGraph V) (p : ℕ) (V_fam : Fin p → Set V) : Prop :=
  (∀ i, IsDeltaConvex G (V_fam i)) ∧ (⋃ i, V_fam i) = Set.univ ∧
    ∀ i, ¬ (V_fam i ⊆ ⋃ j ∈ ({j : Fin p | j ≠ i} : Set (Fin p)), V_fam j)

/-- Definitional expansion of `IsDeltaConvexCover`. -/
theorem isDeltaConvexCover_def (G : SimpleGraph V) (p : ℕ) (V_fam : Fin p → Set V) :
    IsDeltaConvexCover G p V_fam =
      ((∀ i, IsDeltaConvex G (V_fam i)) ∧ (⋃ i, V_fam i) = Set.univ ∧
        ∀ i, ¬ (V_fam i ⊆ ⋃ j ∈ ({j : Fin p | j ≠ i} : Set (Fin p)), V_fam j)) := by rfl

@[simp, grind =]
theorem isDeltaConvexCover_iff {G : SimpleGraph V} {p : ℕ} {V_fam : Fin p → Set V} :
    IsDeltaConvexCover G p V_fam ↔
      (∀ i, IsDeltaConvex G (V_fam i)) ∧ (⋃ i, V_fam i) = Set.univ ∧
        ∀ i, ¬ (V_fam i ⊆ ⋃ j ∈ ({j : Fin p | j ≠ i} : Set (Fin p)), V_fam j) := by rfl

/-- Every part `V_fam i` of a $\Delta$-convex `p`-cover contains a private vertex absent from all
`V_fam j` with `j ≠ i`. -/
theorem IsDeltaConvexCover.exists_mem_not_mem_other {G : SimpleGraph V} {p : ℕ}
    {V_fam : Fin p → Set V} (h : IsDeltaConvexCover G p V_fam) (i : Fin p) :
    ∃ x ∈ V_fam i, ∀ j : Fin p, j ≠ i → x ∉ V_fam j := by
  rcases Set.not_subset.mp (h.2.2 i) with ⟨x, hxi, hxnot⟩
  exact ⟨x, hxi, fun j hji hxj ↦ hxnot (Set.mem_biUnion hji hxj)⟩

/-- Every part of a $\Delta$-convex `p`-cover is nonempty. -/
theorem IsDeltaConvexCover.nonempty_part {G : SimpleGraph V} {p : ℕ} {V_fam : Fin p → Set V}
    (h : IsDeltaConvexCover G p V_fam) (i : Fin p) : (V_fam i).Nonempty := by
  rcases h.exists_mem_not_mem_other i with ⟨x, hxi, -⟩
  exact ⟨x, hxi⟩

/-- When `2 ≤ p`, every part of a $\Delta$-convex `p`-cover is a proper subset of `Set.univ`. -/
theorem IsDeltaConvexCover.ssubset_univ {G : SimpleGraph V} {p : ℕ} {V_fam : Fin p → Set V}
    (h : IsDeltaConvexCover G p V_fam) (hp : 2 ≤ p) (i : Fin p) : V_fam i ⊂ Set.univ := by
  rw [Set.ssubset_univ_iff]
  let j : Fin p := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro heq
    have hval : i.1 = j.1 := congrArg Fin.val heq
    by_cases h0 : i.1 = 0 <;> simp [j, h0] at hval
  rcases h.exists_mem_not_mem_other j with ⟨x, -, hnot⟩
  exact fun huniv ↦ hnot i hij (huniv ▸ Set.mem_univ x)

/-- On a finite vertex type, existence of a $\Delta$-convex `p`-cover with `2 ≤ p` implies
`2 ≤ Nat.card V`. -/
theorem IsDeltaConvexCover.two_le_natCard {G : SimpleGraph V} {p : ℕ} {V_fam : Fin p → Set V}
    [Finite V] (h : IsDeltaConvexCover G p V_fam) (hp : 2 ≤ p) : 2 ≤ Nat.card V := by
  cases nonempty_fintype V
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := fun heq ↦ Nat.one_ne_zero (congrArg Fin.val heq)
  rcases h.exists_mem_not_mem_other i₀ with ⟨x₀, -, hnot₀⟩
  rcases h.nonempty_part i₁ with ⟨x₁, hx₁⟩
  have : Nontrivial V := ⟨⟨x₀, x₁, fun heq ↦ hnot₀ i₁ h10 (heq ▸ hx₁)⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- Graph isomorphisms preserve and reflect $\Delta$-convex `p`-covers. -/
theorem isDeltaConvexCover_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {p : ℕ} {V_fam : Fin p → Set V} :
    IsDeltaConvexCover G p V_fam ↔ IsDeltaConvexCover H p (fun i ↦ e '' V_fam i) := by
  rw [isDeltaConvexCover_iff, isDeltaConvexCover_iff]
  refine ⟨fun ⟨hc, hu, hn⟩ ↦ ⟨fun i ↦ (isDeltaConvex_iso_iff e).mp (hc i), ?_, ?_⟩,
    fun ⟨hc, hu, hn⟩ ↦ ⟨fun i ↦ (isDeltaConvex_iso_iff e).mpr (hc i), ?_, ?_⟩⟩
  · rw [← Set.image_iUnion, hu, Set.image_univ_of_surjective e.surjective]
  · intro i hsub
    apply hn i
    intro x hx
    have hex := hsub ⟨x, hx, rfl⟩
    rw [Set.mem_iUnion₂] at hex ⊢
    rcases hex with ⟨j, hj, y, hy, hey⟩
    exact ⟨j, hj, e.injective hey ▸ hy⟩
  · apply Set.image_injective.mpr e.injective
    rw [Set.image_iUnion, hu, Set.image_univ_of_surjective e.surjective]
  · intro i hsub
    apply hn i
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hsub hx
    rw [Set.mem_iUnion₂] at hx' ⊢
    rcases hx' with ⟨j, hj, hxj⟩
    exact ⟨j, hj, x, hxj, rfl⟩

/-- A family `V_fam : Fin p → Set V` is a $\Delta$-convex `p`-partition of `G` if every `V_fam i`
is $\Delta$-convex and nonempty, the sets are pairwise disjoint, and their union is `Set.univ`. -/
def IsDeltaConvexPartition (G : SimpleGraph V) (p : ℕ) (V_fam : Fin p → Set V) : Prop :=
  (∀ i, IsDeltaConvex G (V_fam i)) ∧ (∀ i, (V_fam i).Nonempty) ∧
    Pairwise (Disjoint on V_fam) ∧ (⋃ i, V_fam i) = Set.univ

/-- Definitional expansion of `IsDeltaConvexPartition`. -/
theorem isDeltaConvexPartition_def (G : SimpleGraph V) (p : ℕ) (V_fam : Fin p → Set V) :
    IsDeltaConvexPartition G p V_fam =
      ((∀ i, IsDeltaConvex G (V_fam i)) ∧ (∀ i, (V_fam i).Nonempty) ∧
        Pairwise (Disjoint on V_fam) ∧ (⋃ i, V_fam i) = Set.univ) := by rfl

@[simp, grind =]
theorem isDeltaConvexPartition_iff {G : SimpleGraph V} {p : ℕ} {V_fam : Fin p → Set V} :
    IsDeltaConvexPartition G p V_fam ↔
      (∀ i, IsDeltaConvex G (V_fam i)) ∧ (∀ i, (V_fam i).Nonempty) ∧
        Pairwise (Disjoint on V_fam) ∧ (⋃ i, V_fam i) = Set.univ := by rfl

/-- Every $\Delta$-convex `p`-partition of `G` is a $\Delta$-convex `p`-cover of `G`. -/
theorem IsDeltaConvexPartition.isDeltaConvexCover {G : SimpleGraph V} {p : ℕ}
    {V_fam : Fin p → Set V} (h : IsDeltaConvexPartition G p V_fam) :
    IsDeltaConvexCover G p V_fam := by
  rcases h with ⟨hconv, hne, hdisj, huniv⟩
  refine ⟨hconv, huniv, fun i hsub ↦ ?_⟩
  rcases hne i with ⟨x, hxi⟩
  rcases Set.mem_iUnion₂.mp (hsub hxi) with ⟨j, hji, hxj⟩
  exact Set.disjoint_left.mp (hdisj (Ne.symm hji)) hxi hxj

/-- Graph isomorphisms preserve and reflect $\Delta$-convex `p`-partitions. -/
theorem isDeltaConvexPartition_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {p : ℕ} {V_fam : Fin p → Set V} :
    IsDeltaConvexPartition G p V_fam ↔ IsDeltaConvexPartition H p (fun i ↦ e '' V_fam i) := by
  rw [isDeltaConvexPartition_iff, isDeltaConvexPartition_iff]
  refine ⟨fun ⟨hc, hne, hd, hu⟩ ↦ ⟨fun i ↦ (isDeltaConvex_iso_iff e).mp (hc i),
    fun i ↦ (hne i).image e, fun i j hij ↦ Set.disjoint_image_of_injective e.injective (hd hij),
    ?_⟩, fun ⟨hc, hne, hd, hu⟩ ↦ ⟨fun i ↦ (isDeltaConvex_iso_iff e).mpr (hc i),
    fun i ↦ Set.image_nonempty.mp (hne i),
    fun i j hij ↦ (Set.disjoint_image_iff e.injective).mp (hd hij), ?_⟩⟩
  · rw [← Set.image_iUnion, hu, Set.image_univ_of_surjective e.surjective]
  · apply Set.image_injective.mpr e.injective
    rw [Set.image_iUnion, hu, Set.image_univ_of_surjective e.surjective]

private theorem exists_singletonPartition (G : SimpleGraph V) [Finite V] :
    ∃ V_fam : Fin (Nat.card V) → Set V, IsDeltaConvexPartition G (Nat.card V) V_fam := by
  cases nonempty_fintype V
  classical
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  refine ⟨fun i ↦ {e.symm i}, fun i ↦ isDeltaConvex_singleton G _,
    fun i ↦ Set.singleton_nonempty _,
    fun i j hij ↦ Set.disjoint_singleton.mpr (e.symm.injective.ne hij), ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact ⟨e x, (e.symm_apply_apply x).symm⟩

/-- The $\Delta$-convex cover number $\phi_c(G)$ of a simple graph `G`, defined as the least
integer `p ≥ 2` for which `G` admits a $\Delta$-convex `p`-cover. -/
noncomputable def deltaCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexCover G p V_fam}

/-- The $\Delta$-convex partition number $\Theta_c(G)$ of a simple graph `G`, defined as the least
integer `p ≥ 2` for which `G` admits a $\Delta$-convex `p`-partition. -/
noncomputable def deltaPartitionNum (G : SimpleGraph V) : ℕ :=
  sInf {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam}

/-- Definitional expansion of `deltaCoverNum`. -/
theorem deltaCoverNum_def (G : SimpleGraph V) :
    deltaCoverNum G =
      sInf {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexCover G p V_fam} := by rfl

/-- Definitional expansion of `deltaPartitionNum`. -/
theorem deltaPartitionNum_def (G : SimpleGraph V) :
    deltaPartitionNum G =
      sInf {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam} := by rfl

/-- Any $\Delta$-convex `p`-cover with `2 ≤ p` bounds `deltaCoverNum G` from above. -/
theorem IsDeltaConvexCover.deltaCoverNum_le {G : SimpleGraph V} {p : ℕ} {V_fam : Fin p → Set V}
    (h : IsDeltaConvexCover G p V_fam) (hp : 2 ≤ p) : deltaCoverNum G ≤ p :=
  Nat.sInf_le ⟨hp, V_fam, h⟩

/-- Any $\Delta$-convex `p`-partition with `2 ≤ p` bounds `deltaPartitionNum G` from above. -/
theorem IsDeltaConvexPartition.deltaPartitionNum_le {G : SimpleGraph V} {p : ℕ}
    {V_fam : Fin p → Set V} (h : IsDeltaConvexPartition G p V_fam) (hp : 2 ≤ p) :
    deltaPartitionNum G ≤ p :=
  Nat.sInf_le ⟨hp, V_fam, h⟩

/-- Whenever `G` admits some $\Delta$-convex `p`-cover with `2 ≤ p`, `2 ≤ deltaCoverNum G`. -/
theorem two_le_deltaCoverNum_of_exists {G : SimpleGraph V}
    (hex : ∃ p, 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexCover G p V_fam) :
    2 ≤ deltaCoverNum G := by
  have hne : {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexCover G p V_fam}.Nonempty :=
    hex
  exact (Nat.sInf_mem hne).1

/-- Whenever `G` admits some $\Delta$-convex `p`-partition with `2 ≤ p`,
`2 ≤ deltaPartitionNum G`. -/
theorem two_le_deltaPartitionNum_of_exists {G : SimpleGraph V}
    (hex : ∃ p, 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam) :
    2 ≤ deltaPartitionNum G := by
  have hne :
      {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam}.Nonempty := hex
  exact (Nat.sInf_mem hne).1

/-- Whenever `G` admits some $\Delta$-convex `p`-partition with `2 ≤ p`,
`deltaCoverNum G ≤ deltaPartitionNum G`. -/
theorem deltaCoverNum_le_deltaPartitionNum_of_exists {G : SimpleGraph V}
    (hex : ∃ p, 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam) :
    deltaCoverNum G ≤ deltaPartitionNum G := by
  have hne :
      {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam}.Nonempty := hex
  rcases Nat.sInf_mem hne with ⟨hp, V_fam, hpart⟩
  exact hpart.isDeltaConvexCover.deltaCoverNum_le hp

/-- On any finite graph of order at least `2`, a minimizing $\Delta$-convex cover of size
`deltaCoverNum G ≥ 2` exists. -/
theorem exists_isDeltaConvexCover_deltaCoverNum (G : SimpleGraph V) [Finite V]
    (hcard : 2 ≤ Nat.card V) :
    2 ≤ deltaCoverNum G ∧
      ∃ V_fam : Fin (deltaCoverNum G) → Set V, IsDeltaConvexCover G (deltaCoverNum G) V_fam := by
  rcases exists_singletonPartition G with ⟨V_fam, hpart⟩
  have hne : {p : ℕ | 2 ≤ p ∧ ∃ W_fam : Fin p → Set V, IsDeltaConvexCover G p W_fam}.Nonempty :=
    ⟨Nat.card V, hcard, V_fam, hpart.isDeltaConvexCover⟩
  exact Nat.sInf_mem hne

/-- On any finite graph of order at least `2`, a minimizing $\Delta$-convex partition of size
`deltaPartitionNum G ≥ 2` exists. -/
theorem exists_isDeltaConvexPartition_deltaPartitionNum (G : SimpleGraph V) [Finite V]
    (hcard : 2 ≤ Nat.card V) :
    2 ≤ deltaPartitionNum G ∧
      ∃ V_fam : Fin (deltaPartitionNum G) → Set V,
        IsDeltaConvexPartition G (deltaPartitionNum G) V_fam := by
  rcases exists_singletonPartition G with ⟨V_fam, hpart⟩
  have hne :
      {p : ℕ | 2 ≤ p ∧ ∃ W_fam : Fin p → Set V, IsDeltaConvexPartition G p W_fam}.Nonempty :=
    ⟨Nat.card V, hcard, V_fam, hpart⟩
  exact Nat.sInf_mem hne

/-- On a finite graph of order at least `2`, `2 ≤ deltaCoverNum G`. -/
theorem two_le_deltaCoverNum (G : SimpleGraph V) [Finite V] (hcard : 2 ≤ Nat.card V) :
    2 ≤ deltaCoverNum G :=
  (exists_isDeltaConvexCover_deltaCoverNum G hcard).1

/-- On a finite graph of order at least `2`, `2 ≤ deltaPartitionNum G`. -/
theorem two_le_deltaPartitionNum (G : SimpleGraph V) [Finite V] (hcard : 2 ≤ Nat.card V) :
    2 ≤ deltaPartitionNum G :=
  (exists_isDeltaConvexPartition_deltaPartitionNum G hcard).1

/-- On a finite graph of order at least `2`, `deltaCoverNum G ≤ deltaPartitionNum G`. -/
theorem deltaCoverNum_le_deltaPartitionNum (G : SimpleGraph V) [Finite V]
    (hcard : 2 ≤ Nat.card V) : deltaCoverNum G ≤ deltaPartitionNum G := by
  rcases exists_singletonPartition G with ⟨V_fam, hpart⟩
  exact deltaCoverNum_le_deltaPartitionNum_of_exists ⟨Nat.card V, hcard, V_fam, hpart⟩

/-- On a finite graph of order at least `2`, `deltaPartitionNum G ≤ Nat.card V`. -/
theorem deltaPartitionNum_le_natCard (G : SimpleGraph V) [Finite V] (hcard : 2 ≤ Nat.card V) :
    deltaPartitionNum G ≤ Nat.card V := by
  rcases exists_singletonPartition G with ⟨_, hpart⟩
  exact hpart.deltaPartitionNum_le hcard

/-- On a finite graph of order at least `2`, `deltaCoverNum G ≤ Nat.card V`. -/
theorem deltaCoverNum_le_natCard (G : SimpleGraph V) [Finite V] (hcard : 2 ≤ Nat.card V) :
    deltaCoverNum G ≤ Nat.card V :=
  (deltaCoverNum_le_deltaPartitionNum G hcard).trans (deltaPartitionNum_le_natCard G hcard)

/-- Isomorphic graphs have equal $\Delta$-convex cover numbers. -/
theorem deltaCoverNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    deltaCoverNum G = deltaCoverNum H := by
  rw [deltaCoverNum_def, deltaCoverNum_def]
  congr 1; ext p
  exact and_congr_right fun _ ↦
    ⟨fun ⟨V_fam, h⟩ ↦ ⟨fun i ↦ e '' V_fam i, (isDeltaConvexCover_iso_iff e).mp h⟩,
      fun ⟨W_fam, h⟩ ↦ ⟨fun i ↦ e.symm '' W_fam i, (isDeltaConvexCover_iso_iff e.symm).mp h⟩⟩

/-- Isomorphic graphs have equal $\Delta$-convex partition numbers. -/
theorem deltaPartitionNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    deltaPartitionNum G = deltaPartitionNum H := by
  rw [deltaPartitionNum_def, deltaPartitionNum_def]
  congr 1; ext p
  exact and_congr_right fun _ ↦
    ⟨fun ⟨V_fam, h⟩ ↦ ⟨fun i ↦ e '' V_fam i, (isDeltaConvexPartition_iso_iff e).mp h⟩,
      fun ⟨W_fam, h⟩ ↦ ⟨fun i ↦ e.symm '' W_fam i, (isDeltaConvexPartition_iso_iff e.symm).mp h⟩⟩

private theorem isDeltaConvexPartition_two_of_isDeltaExtreme {G : SimpleGraph V} [Nontrivial V]
    {v : V} (hv : IsDeltaExtreme G v) :
    IsDeltaConvexPartition G 2 (fun i : Fin 2 ↦ if i = 0 then {v} else {v}ᶜ) := by
  rcases exists_ne v with ⟨w, hwv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isDeltaConvex_singleton G v
    · exact hv
  · intro i
    fin_cases i
    · exact Set.singleton_nonempty v
    · exact ⟨w, hwv⟩
  · intro i j hij
    rw [Function.onFun]
    fin_cases i <;> fin_cases j <;> simp_all
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxv : x = v
    · exact ⟨0, by simp [hxv]⟩
    · exact ⟨1, by simp [hxv]⟩

/-- If a graph `G` on at least two vertices has a $\Delta$-extreme vertex `v`, then
`deltaPartitionNum G = 2`. -/
theorem deltaPartitionNum_eq_two_of_isDeltaExtreme {G : SimpleGraph V} [Nontrivial V] {v : V}
    (hv : IsDeltaExtreme G v) : deltaPartitionNum G = 2 := by
  have hpart := isDeltaConvexPartition_two_of_isDeltaExtreme hv
  exact le_antisymm (hpart.deltaPartitionNum_le le_rfl)
    (two_le_deltaPartitionNum_of_exists ⟨2, le_rfl, _, hpart⟩)

/-- If a graph `G` on at least two vertices has a $\Delta$-extreme vertex `v`, then
`deltaCoverNum G = 2`. -/
theorem deltaCoverNum_eq_two_of_isDeltaExtreme {G : SimpleGraph V} [Nontrivial V] {v : V}
    (hv : IsDeltaExtreme G v) : deltaCoverNum G = 2 := by
  have hcov := (isDeltaConvexPartition_two_of_isDeltaExtreme hv).isDeltaConvexCover
  exact le_antisymm (hcov.deltaCoverNum_le le_rfl)
    (two_le_deltaCoverNum_of_exists ⟨2, le_rfl, _, hcov⟩)

/-- If a graph `G` on at least two vertices is `k`-colorable with `2 ≤ k`, then `G` admits a
$\Delta$-convex `p`-partition with `2 ≤ p ≤ k`. -/
theorem exists_isDeltaConvexPartition_of_colorable {G : SimpleGraph V} [Nontrivial V] {k : ℕ}
    (hk : 2 ≤ k) (hc : G.Colorable k) :
    ∃ p, 2 ≤ p ∧ p ≤ k ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam := by
  classical
  rcases hc with ⟨c⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ (c ⁻¹' {i}).Nonempty)
  have hSk : S.card ≤ k := (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  by_cases hS2 : 2 ≤ S.card
  · let e : Fin S.card ≃ {i : Fin k // i ∈ S} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    refine ⟨S.card, hS2, hSk, fun j ↦ c ⁻¹' {(e j).1}, ?_⟩
    rw [isDeltaConvexPartition_iff]
    refine ⟨fun j ↦ isDeltaConvex_of_isIndepSet fun u hu v hv _ hadj ↦
      c.valid hadj (hu.trans hv.symm), fun j ↦ (Finset.mem_filter.mp (e j).2).2, ?_, ?_⟩
    · intro j₁ j₂ hj
      have hne : (e j₁).1 ≠ (e j₂).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hj)
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      have hxS : c x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩
      exact ⟨e.symm ⟨c x, hxS⟩, by simp⟩
  · rcases exists_pair_ne V with ⟨v₀, _, _⟩
    have hv₀ : IsDeltaExtreme G v₀ := by
      rw [isDeltaExtreme_iff_not_mem_triangle]
      intro u _ hadj _ _
      have hcv₀ : c v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, rfl⟩⟩
      have hcu : c u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
      have hlt : 1 < S.card := Finset.one_lt_card.mpr ⟨c v₀, hcv₀, c u, hcu, c.valid hadj⟩
      omega
    exact ⟨2, le_rfl, hk, _, isDeltaConvexPartition_two_of_isDeltaExtreme hv₀⟩

/-- If `G` on at least two vertices is `k`-colorable with `2 ≤ k`, then
`deltaPartitionNum G ≤ k`. -/
theorem deltaPartitionNum_le_of_colorable {G : SimpleGraph V} [Nontrivial V] {k : ℕ}
    (hk : 2 ≤ k) (hc : G.Colorable k) : deltaPartitionNum G ≤ k := by
  rcases exists_isDeltaConvexPartition_of_colorable hk hc with ⟨p, hp2, hpk, _, hpart⟩
  exact (hpart.deltaPartitionNum_le hp2).trans hpk

private lemma exists_adj_and_two_le_colorable {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (∃ u v : V, G.Adj u v) ∧ ∀ k : ℕ, G.Colorable k → 2 ≤ k := by
  have hadj : ∃ u v : V, G.Adj u v := by
    by_contra h
    push Not at h
    exact hG (by ext u v; simp [h u v])
  refine ⟨hadj, fun k ⟨c⟩ ↦ ?_⟩
  rcases hadj with ⟨u, v, huv⟩
  by_contra hlt
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Fin.elim0 (c u)
  · exact c.valid huv (Subsingleton.elim (c u) (c v))

/-- For any graph `G` with at least one edge (`G ≠ ⊥`), `(deltaPartitionNum G : ℕ∞)` is at most
the chromatic number `G.chromaticNumber`. -/
theorem deltaPartitionNum_le_chromaticNumber {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (deltaPartitionNum G : ℕ∞) ≤ G.chromaticNumber := by
  rcases exists_adj_and_two_le_colorable hG with ⟨⟨u, v, huv⟩, hk2⟩
  have : Nontrivial V := ⟨⟨u, v, huv.ne⟩⟩
  exact SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun k hk ↦
    Nat.cast_le.mpr (deltaPartitionNum_le_of_colorable (hk2 k hk) hk)

/-- For any graph `G` with at least one edge (`G ≠ ⊥`), `(deltaCoverNum G : ℕ∞)` is at most
`G.chromaticNumber`. -/
theorem deltaCoverNum_le_chromaticNumber {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (deltaCoverNum G : ℕ∞) ≤ G.chromaticNumber := by
  rcases exists_adj_and_two_le_colorable hG with ⟨⟨u, v, huv⟩, hk2⟩
  have : Nontrivial V := ⟨⟨u, v, huv.ne⟩⟩
  refine SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun k hk ↦ ?_
  rcases exists_isDeltaConvexPartition_of_colorable (hk2 k hk) hk with ⟨p, hp2, hpk, _, hpart⟩
  exact Nat.cast_le.mpr ((hpart.isDeltaConvexCover.deltaCoverNum_le hp2).trans hpk)

/-- For any graph `G` with `2 ≤ ENat.card V` (including `G = ⊥`),
`(deltaPartitionNum G : ℕ∞) ≤ max 2 G.chromaticNumber`. -/
theorem deltaPartitionNum_le_max_two_chromaticNumber {G : SimpleGraph V}
    (hcard : 2 ≤ ENat.card V) : (deltaPartitionNum G : ℕ∞) ≤ max 2 G.chromaticNumber := by
  by_cases hG : G = ⊥
  · subst hG
    have : Nontrivial V := by
      rw [← ENat.one_lt_card_iff_nontrivial]
      exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hcard
    rcases exists_pair_ne V with ⟨v, _, _⟩
    have hv : IsDeltaExtreme (⊥ : SimpleGraph V) v :=
      isDeltaExtreme_iff_not_mem_triangle.mpr fun _ _ h _ _ ↦ False.elim h
    rw [deltaPartitionNum_eq_two_of_isDeltaExtreme hv]
    exact le_max_left (2 : ℕ∞) _
  · exact (deltaPartitionNum_le_chromaticNumber hG).trans (le_max_right 2 _)

/-- On a complete graph `⊤` of finite order `n ≥ 2`, the $\Delta$-convex cover number equals
`n`. -/
theorem deltaCoverNum_top [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    deltaCoverNum (⊤ : SimpleGraph V) = Fintype.card V := by
  have hcardN : 2 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  refine le_antisymm ?_ ?_
  · simpa [Nat.card_eq_fintype_card] using deltaCoverNum_le_natCard (⊤ : SimpleGraph V) hcardN
  · rcases exists_isDeltaConvexCover_deltaCoverNum (⊤ : SimpleGraph V) hcardN with
      ⟨hp2, V_fam, hcov⟩
    have hsing : ∀ i : Fin (deltaCoverNum (⊤ : SimpleGraph V)), ∃ x : V, V_fam i = {x} := by
      intro i
      have hsub : (V_fam i).Subsingleton :=
        (isDeltaConvex_top_iff.mp (hcov.1 i)).resolve_left (hcov.ssubset_univ hp2 i).ne
      rcases hcov.nonempty_part i with ⟨x, hx⟩
      exact ⟨x, Set.Subset.antisymm (fun y hy ↦ hsub hy hx) (Set.singleton_subset_iff.mpr hx)⟩
    choose f hf using hsing
    have hsurj : Function.Surjective f := fun x ↦ by
      rcases Set.mem_iUnion.mp (hcov.2.1.symm ▸ Set.mem_univ x) with ⟨i, hxi⟩
      exact ⟨i, (Set.mem_singleton_iff.mp (hf i ▸ hxi)).symm⟩
    simpa using Fintype.card_le_of_surjective f hsurj

/-- On a complete graph `⊤` of finite order `n ≥ 2`, the $\Delta$-convex partition number equals
`n`. -/
theorem deltaPartitionNum_top [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    deltaPartitionNum (⊤ : SimpleGraph V) = Fintype.card V := by
  have hcardN : 2 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  refine le_antisymm ?_ ?_
  · simpa [Nat.card_eq_fintype_card] using
      deltaPartitionNum_le_natCard (⊤ : SimpleGraph V) hcardN
  · rw [← deltaCoverNum_top hcard]
    exact deltaCoverNum_le_deltaPartitionNum (⊤ : SimpleGraph V) hcardN

/-- Every connected nontrivial graph has at least one edge (`G ≠ ⊥`). In particular, every graph
satisfying the Section 1 standing assumption (`partition.tex`, line 185: connected of order at
least `3`) satisfies `G ≠ ⊥`. -/
theorem ne_bot_of_connected_nontrivial {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) : G ≠ ⊥ := fun hbot ↦ by
  rcases exists_pair_ne V with ⟨u, v, huv⟩
  rcases hconn.preconnected u v with ⟨p⟩
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => rw [hbot] at hadj; exact hadj

/-- Sharpness witness for the `G ≠ ⊥` guard in `deltaCoverNum_le_chromaticNumber` and
`deltaPartitionNum_le_chromaticNumber` (outside the Section 1 standing assumption of connected
graphs of order at least `3`, `partition.tex`, line 185): on the edgeless graph
$\overline{K}_2 = (\bot : \text{SimpleGraph (Fin 2)})$, every adjacent pair vacuously forms a
$\Delta$-hull set, yet `deltaCoverNum = deltaPartitionNum = 2` while `chromaticNumber = 1`. -/
theorem edgeless_two_chromatic_counterexample :
    (∀ ⦃u v : Fin 2⦄, (⊥ : SimpleGraph (Fin 2)).Adj u v →
        IsDeltaHullSet (⊥ : SimpleGraph (Fin 2)) {u, v}) ∧
      deltaCoverNum (⊥ : SimpleGraph (Fin 2)) = 2 ∧
      deltaPartitionNum (⊥ : SimpleGraph (Fin 2)) = 2 ∧
      (⊥ : SimpleGraph (Fin 2)).chromaticNumber = 1 ∧
      ((⊥ : SimpleGraph (Fin 2)).chromaticNumber <
        (deltaCoverNum (⊥ : SimpleGraph (Fin 2)) : ℕ∞)) ∧
      ((⊥ : SimpleGraph (Fin 2)).chromaticNumber <
        (deltaPartitionNum (⊥ : SimpleGraph (Fin 2)) : ℕ∞)) := by
  have hext : IsDeltaExtreme (⊥ : SimpleGraph (Fin 2)) 0 :=
    isDeltaExtreme_iff_not_mem_triangle.mpr fun _ _ h _ _ ↦ False.elim h
  have hcov : deltaCoverNum (⊥ : SimpleGraph (Fin 2)) = 2 :=
    deltaCoverNum_eq_two_of_isDeltaExtreme hext
  have hpart : deltaPartitionNum (⊥ : SimpleGraph (Fin 2)) = 2 :=
    deltaPartitionNum_eq_two_of_isDeltaExtreme hext
  have hchi : (⊥ : SimpleGraph (Fin 2)).chromaticNumber = 1 := by
    have h1 : (⊥ : SimpleGraph (Fin 2)).Colorable 1 :=
      ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) (fun h _ ↦ False.elim h)⟩
    have hpos : (1 : ℕ∞) ≤ (⊥ : SimpleGraph (Fin 2)).chromaticNumber :=
      SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun m ⟨c⟩ ↦ by
        rcases Fin.pos_iff_nonempty.mp (Fin.pos (c 0)) with _
        exact_mod_cast Nat.succ_le_of_lt (Fin.pos (c 0))
    exact le_antisymm h1.chromaticNumber_le hpos
  refine ⟨fun _ _ h ↦ False.elim h, hcov, hpart, hchi, ?_, ?_⟩
  · rw [hcov, hchi]; decide
  · rw [hpart, hchi]; decide

end CoversAndPartitions

end Papers.arxiv_2501_16960
