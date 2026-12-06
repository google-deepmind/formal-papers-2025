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

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Transit Functions, Stress Intervals, and Stress Convexity Invariants

Formalizes the foundational definitions and inequalities from Section 1 and the opening of
Section 3 of Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela,
Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh, *On the stress transit function*
(`arXiv:2502.09153`).

## Main declarations

- **Transit axioms & intervals**: `IsTransitFunction`, `geodesicInterval`, `stressInterval`,
  `stressInterval_subset_geodesicInterval`, `isTransitFunction_stressInterval`,
  `stressInterval_eq_empty_of_not_reachable`, `Iso.stressInterval_image`.
- **Stress convexity, closure & hull**: `IsStressConvex`, `isStressConvex_empty`,
  `isStressConvex_univ`, `isStressConvex_singleton`, `isStressConvex_sInter`, `stressClosure`,
  `IsStressSet`, `stressHull`, `subset_stressHull`, `isStressConvex_stressHull`,
  `stressHull_minimal`, `IsStressHullSet`, `IsStressSet.isStressHullSet`.
- **Extreme vertices & cardinality invariants**: `IsStressExtremeIn`, `IsStressExtreme`,
  `stressExtremeSet`, `stressNumber`, `stressHullNumber`,
  `stressExtremeSet_subset_of_isStressHullSet`, `card_stressExtremeSet_le_stressHullNumber`,
  `stressHullNumber_le_stressNumber`, `stressNumber_le_card`, `two_le_stressHullNumber`.

## Source correspondence

- `main.tex`, Section 1 (`\label{inter}` and inline definitions)
  and Section 3 (opening inequality chain $|Ext_s(G)| \le sh(G) \le sn(G)$ and lower bound
  $2 \le sh(G)$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### 1. Transit Functions, Geodesic Intervals, and Stress Intervals -/

section TransitAndIntervals

variable {V W : Type*}

/-- A **transit function** on a type `V` is a binary set-valued map `R : V → V → Set V`
satisfying the three transit axioms:
- `(t1)`: `x ∈ R x y` for all `x, y : V`,
- `(t2)`: `R x y = R y x` for all `x, y : V`,
- `(t3)`: `R x x = {x}` for all `x : V`. -/
def IsTransitFunction (R : V → V → Set V) : Prop :=
  (∀ x y : V, x ∈ R x y) ∧ (∀ x y : V, R x y = R y x) ∧ (∀ x : V, R x x = {x})

lemma isTransitFunction_def (R : V → V → Set V) :
    IsTransitFunction R =
      ((∀ x y : V, x ∈ R x y) ∧ (∀ x y : V, R x y = R y x) ∧ (∀ x : V, R x x = {x})) := rfl

@[simp, grind =]
lemma isTransitFunction_iff {R : V → V → Set V} :
    IsTransitFunction R ↔
      (∀ x y : V, x ∈ R x y) ∧ (∀ x y : V, R x y = R y x) ∧ (∀ x : V, R x x = {x}) := Iff.rfl

/-- The **geodesic interval** `I_G(u, v)` between vertices `u` and `v` of a simple graph `G`:
the set of vertices lying on at least one shortest `u,v`-walk in `G`. When `u` and `v` lie in
different connected components, `geodesicInterval G u v = ∅`. -/
def geodesicInterval (G : SimpleGraph V) (u v : V) : Set V :=
  {w : V | ∃ p : G.Walk u v, p.IsGeodesic ∧ w ∈ p.support}

lemma geodesicInterval_def (G : SimpleGraph V) (u v : V) :
    geodesicInterval G u v = {w : V | ∃ p : G.Walk u v, p.IsGeodesic ∧ w ∈ p.support} := rfl

@[simp, grind =]
lemma mem_geodesicInterval {G : SimpleGraph V} {u v w : V} :
    w ∈ geodesicInterval G u v ↔ ∃ p : G.Walk u v, p.IsGeodesic ∧ w ∈ p.support := Iff.rfl

/-- Characterization of `geodesicInterval G u v` in terms of reachability and graph distance:
`w ∈ I_G(u, v)` if and only if `w` is reachable from `u` and `v` and
`G.dist u w + G.dist w v = G.dist u v`. -/
theorem mem_geodesicInterval_iff_dist {G : SimpleGraph V} {u v w : V} :
    w ∈ geodesicInterval G u v ↔
      G.Reachable u w ∧ G.Reachable w v ∧ G.dist u w + G.dist w v = G.dist u v := by
  constructor
  · rintro ⟨p, hp, hw⟩
    obtain ⟨q₁, q₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hw
    have hp_len : p.length = G.dist u v := hp
    have hq₁_len : G.dist u w ≤ q₁.length := dist_le q₁
    have hq₂_len : G.dist w v ≤ q₂.length := dist_le q₂
    have hsum : q₁.length + q₂.length = G.dist u v := by
      rw [← hp_len, hp_eq, Walk.length_append]
    have huw : G.Reachable u w := ⟨q₁⟩
    have hwv : G.Reachable w v := ⟨q₂⟩
    obtain ⟨r₁, hr₁⟩ := huw.exists_walk_length_eq_dist
    obtain ⟨r₂, hr₂⟩ := hwv.exists_walk_length_eq_dist
    have hge : G.dist u v ≤ G.dist u w + G.dist w v := by
      calc G.dist u v ≤ (r₁.append r₂).length := dist_le (r₁.append r₂)
        _ = G.dist u w + G.dist w v := by rw [Walk.length_append, hr₁, hr₂]
    exact ⟨huw, hwv, by omega⟩
  · rintro ⟨huw, hwv, hdist⟩
    obtain ⟨p₁, hp₁⟩ := huw.exists_walk_length_eq_dist
    obtain ⟨p₂, hp₂⟩ := hwv.exists_walk_length_eq_dist
    refine ⟨p₁.append p₂, ?_, ?_⟩
    · change (p₁.append p₂).length = G.dist u v
      rw [Walk.length_append, hp₁, hp₂, hdist]
    · rw [Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support p₁)

/-- If `u` and `v` are not reachable in `G`, then `geodesicInterval G u v = ∅`. -/
@[simp]
theorem geodesicInterval_eq_empty_of_not_reachable {G : SimpleGraph V} {u v : V}
    (h : ¬G.Reachable u v) : geodesicInterval G u v = ∅ := by
  ext w
  simp only [mem_geodesicInterval, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun p _ ↦ h ⟨p⟩

/-- Symmetry of geodesic intervals: `I_G(u, v) = I_G(v, u)`. -/
theorem geodesicInterval_comm (G : SimpleGraph V) (u v : V) :
    geodesicInterval G u v = geodesicInterval G v u := by
  ext w
  simp only [mem_geodesicInterval]
  exact ⟨fun ⟨p, hp, hw⟩ ↦ ⟨p.reverse, hp.reverse, by simpa [Walk.support_reverse] using hw⟩,
    fun ⟨p, hp, hw⟩ ↦ ⟨p.reverse, hp.reverse, by simpa [Walk.support_reverse] using hw⟩⟩

/-- Self geodesic interval: `I_G(x, x) = {x}`. -/
@[simp]
theorem geodesicInterval_self (G : SimpleGraph V) (x : V) :
    geodesicInterval G x x = {x} := by
  ext w
  simp only [mem_geodesicInterval_iff_dist, dist_self, Nat.add_eq_zero_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxw, _, hd, _⟩ ↦ (hxw.dist_eq_zero_iff.mp hd).symm, by rintro rfl; simp⟩

/-- The **stress interval** `S_G(u, v)` between vertices `u` and `v` of a simple graph `G`:
the set of vertices lying on *every* shortest `u,v`-walk in `G` when `u` and `v` are reachable,
and `∅` when `u` and `v` belong to different connected components. -/
def stressInterval (G : SimpleGraph V) (u v : V) : Set V :=
  {x : V | G.Reachable u v ∧ ∀ p : G.Walk u v, p.IsGeodesic → x ∈ p.support}

lemma stressInterval_def (G : SimpleGraph V) (u v : V) :
    stressInterval G u v =
      {x : V | G.Reachable u v ∧ ∀ p : G.Walk u v, p.IsGeodesic → x ∈ p.support} := rfl

@[simp, grind =]
lemma mem_stressInterval {G : SimpleGraph V} {u v x : V} :
    x ∈ stressInterval G u v ↔
      G.Reachable u v ∧ ∀ p : G.Walk u v, p.IsGeodesic → x ∈ p.support := Iff.rfl

/-- Every stress interval is contained in the corresponding geodesic interval:
`S_G(u, v) ⊆ I_G(u, v)`. -/
theorem stressInterval_subset_geodesicInterval (G : SimpleGraph V) (u v : V) :
    stressInterval G u v ⊆ geodesicInterval G u v := by
  intro x ⟨huv, hx⟩
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  exact ⟨p, hp, hx p hp⟩

/-- When `u` and `v` belong to different connected components, `S_G(u, v) = ∅`. -/
@[simp]
theorem stressInterval_eq_empty_of_not_reachable {G : SimpleGraph V} {u v : V}
    (h : ¬G.Reachable u v) : stressInterval G u v = ∅ := by
  ext x
  simp only [mem_stressInterval, h, false_and, Set.mem_empty_iff_false]

/-- Left endpoint membership: if `G.Reachable u v`, then `u ∈ S_G(u, v)`. -/
theorem left_mem_stressInterval {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    u ∈ stressInterval G u v :=
  ⟨h, fun p _ ↦ Walk.start_mem_support p⟩

/-- Right endpoint membership: if `G.Reachable u v`, then `v ∈ S_G(u, v)`. -/
theorem right_mem_stressInterval {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    v ∈ stressInterval G u v :=
  ⟨h, fun p _ ↦ Walk.end_mem_support p⟩

/-- Symmetry of stress intervals (`(t2)`): `S_G(u, v) = S_G(v, u)`. -/
theorem stressInterval_comm (G : SimpleGraph V) (u v : V) :
    stressInterval G u v = stressInterval G v u := by
  ext x
  simp only [mem_stressInterval]
  refine ⟨fun ⟨huv, hx⟩ ↦ ⟨huv.symm, fun p hp ↦ ?_⟩,
    fun ⟨hvu, hx⟩ ↦ ⟨hvu.symm, fun p hp ↦ ?_⟩⟩
  · simpa [Walk.support_reverse] using hx p.reverse hp.reverse
  · simpa [Walk.support_reverse] using hx p.reverse hp.reverse

/-- Diagonal stress interval (`(t3)`): `S_G(x, x) = {x}`. -/
@[simp]
theorem stressInterval_self (G : SimpleGraph V) (x : V) :
    stressInterval G x x = {x} := by
  apply Set.Subset.antisymm
  · exact (stressInterval_subset_geodesicInterval G x x).trans (geodesicInterval_self G x).subset
  · rintro y rfl; exact left_mem_stressInterval (Reachable.refl y)

/-- For any connected graph `G`, `stressInterval G` satisfies the three transit axioms
`(t1)`, `(t2)`, and `(t3)`. -/
theorem isTransitFunction_stressInterval {G : SimpleGraph V} (hG : G.Connected) :
    IsTransitFunction (stressInterval G) :=
  ⟨fun x y ↦ left_mem_stressInterval (hG x y),
   fun x y ↦ stressInterval_comm G x y,
   fun x ↦ stressInterval_self G x⟩

/-- Graph isomorphisms preserve stress intervals: `e '' S_G(u, v) = S_H(e u, e v)`. -/
theorem Iso.stressInterval_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    e '' stressInterval G u v = stressInterval H (e u) (e v) := by
  ext y
  simp only [Set.mem_image, mem_stressInterval]
  constructor
  · rintro ⟨x, ⟨huv, hx⟩, hxy⟩
    refine ⟨e.reachable_iff.mpr huv, fun q hq ↦ ?_⟩
    let q' : G.Walk u v :=
      (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    have hq' : q'.IsGeodesic := by
      change q'.length = G.dist u v
      rw [Walk.length_copy, Walk.length_map, ← e.dist_eq u v]
      exact hq
    have hmem := hx q' hq'
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, hz, hz_eq⟩ := hmem
    have : z = y := by simpa [hxy] using congrArg e hz_eq
    exact this ▸ hz
  · rintro ⟨huv, hy⟩
    refine ⟨e.symm y, ⟨e.reachable_iff.mp huv, fun p hp ↦ ?_⟩, e.apply_symm_apply y⟩
    have hmem := hy (p.map e.toHom) (hp.map_iso e)
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, hz, hz_eq⟩ := hmem
    have : e.symm y = z := by simpa using congrArg e.symm hz_eq.symm
    exact this ▸ hz

/-- If `G.Adj u v`, then `S_G(u, v) = {u, v}`. -/
theorem stressInterval_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    stressInterval G u v = {u, v} := by
  apply Set.Subset.antisymm
  · intro x ⟨_, hx⟩
    have hmem := hx hadj.toWalk (Walk.isGeodesic_cons_nil hadj)
    simpa [Adj.toWalk] using hmem
  · intro x hx
    rcases hx with rfl | rfl
    · exact left_mem_stressInterval hadj.reachable
    · exact right_mem_stressInterval hadj.reachable

end TransitAndIntervals

/-! ### 2. Stress Convexity, Stress Closure, Stress Hull, and Extreme Vertices -/

section StressConvexity

variable {V : Type*}

/-- A subset `U : Set V` of vertices of `G` is **stress convex** (or **s-convex**) if
`S_G(u, v) ⊆ U` for all `u, v ∈ U`. -/
def IsStressConvex (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ U → v ∈ U → stressInterval G u v ⊆ U

lemma isStressConvex_def (G : SimpleGraph V) (U : Set V) :
    IsStressConvex G U = (∀ ⦃u v : V⦄, u ∈ U → v ∈ U → stressInterval G u v ⊆ U) := rfl

@[simp, grind =]
lemma isStressConvex_iff {G : SimpleGraph V} {U : Set V} :
    IsStressConvex G U ↔ ∀ ⦃u v : V⦄, u ∈ U → v ∈ U → stressInterval G u v ⊆ U := Iff.rfl

/-- The empty set is stress convex. -/
theorem isStressConvex_empty (G : SimpleGraph V) : IsStressConvex G ∅ := by
  intro _ _ hu; exact hu.elim

/-- The full vertex set `Set.univ` is stress convex. -/
theorem isStressConvex_univ (G : SimpleGraph V) : IsStressConvex G Set.univ :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Every singleton `{v}` is stress convex (`S_G(v, v) = {v}`). -/
theorem isStressConvex_singleton (G : SimpleGraph V) (v : V) : IsStressConvex G {v} := by
  intro u w hu hw
  rw [Set.mem_singleton_iff] at hu hw
  subst hu hw
  simp

/-- Arbitrary intersections of stress-convex sets are stress convex. -/
theorem isStressConvex_sInter {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : ∀ C ∈ ℱ, IsStressConvex G C) : IsStressConvex G (⋂₀ ℱ) := by
  intro u v hu hv x hx C hC
  exact hℱ C hC (hu C hC) (hv C hC) hx

/-- Binary intersections of stress-convex sets are stress convex. -/
theorem IsStressConvex.inter {G : SimpleGraph V} {U W : Set V}
    (hU : IsStressConvex G U) (hW : IsStressConvex G W) : IsStressConvex G (U ∩ W) :=
  fun _ _ hu hv _ hx ↦ ⟨hU hu.1 hv.1 hx, hW hu.2 hv.2 hx⟩

/-- Graph isomorphisms preserve stress convexity. -/
theorem Iso.isStressConvex_image_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (U : Set V) : IsStressConvex H (e '' U) ↔ IsStressConvex G U := by
  constructor
  · intro hU u v hu hv x hx
    have hx' : e x ∈ stressInterval H (e u) (e v) :=
      Iso.stressInterval_image e u v ▸ Set.mem_image_of_mem e hx
    obtain ⟨y, hyU, hy⟩ := hU (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv) hx'
    exact e.injective hy ▸ hyU
  · rintro hU _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ y hy
    rw [← Iso.stressInterval_image e] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Set.mem_image_of_mem e (hU hu hv hx)

/-- The **stress closure** `S_G[U]` of a set `U : Set V`: the union of `S_G(u, v)` over all
pairs `u, v ∈ U`. -/
def stressClosure (G : SimpleGraph V) (U : Set V) : Set V :=
  ⋃ u ∈ U, ⋃ v ∈ U, stressInterval G u v

lemma stressClosure_def (G : SimpleGraph V) (U : Set V) :
    stressClosure G U = ⋃ u ∈ U, ⋃ v ∈ U, stressInterval G u v := rfl

@[simp, grind =]
lemma mem_stressClosure {G : SimpleGraph V} {U : Set V} {x : V} :
    x ∈ stressClosure G U ↔ ∃ u ∈ U, ∃ v ∈ U, x ∈ stressInterval G u v := by
  simp only [stressClosure, Set.mem_iUnion, exists_prop]

/-- Every set `U` is contained in its stress closure `S_G[U]`. -/
theorem subset_stressClosure (G : SimpleGraph V) (U : Set V) :
    U ⊆ stressClosure G U :=
  fun u hu ↦ mem_stressClosure.mpr ⟨u, hu, u, hu, left_mem_stressInterval (Reachable.refl u)⟩

/-- `U` is stress convex if and only if `S_G[U] ⊆ U`. -/
theorem isStressConvex_iff_stressClosure_subset {G : SimpleGraph V} {U : Set V} :
    IsStressConvex G U ↔ stressClosure G U ⊆ U := by
  simp only [isStressConvex_iff, stressClosure_def, Set.iUnion_subset_iff]
  exact ⟨fun h u hu v hv ↦ h hu hv, fun h u v hu hv ↦ h u hu v hv⟩

/-- `U` is stress convex if and only if `S_G[U] = U`. -/
theorem isStressConvex_iff_stressClosure_eq {G : SimpleGraph V} {U : Set V} :
    IsStressConvex G U ↔ stressClosure G U = U :=
  ⟨fun h ↦ Set.Subset.antisymm (isStressConvex_iff_stressClosure_subset.mp h)
    (subset_stressClosure G U),
   fun h ↦ isStressConvex_iff_stressClosure_subset.mpr h.subset⟩

/-- A subset `U : Set V` is a **stress set** of `G` if `S_G[U] = Set.univ`. -/
def IsStressSet (G : SimpleGraph V) (U : Set V) : Prop :=
  stressClosure G U = Set.univ

lemma isStressSet_def (G : SimpleGraph V) (U : Set V) :
    IsStressSet G U = (stressClosure G U = Set.univ) := rfl

@[simp, grind =]
lemma isStressSet_iff {G : SimpleGraph V} {U : Set V} :
    IsStressSet G U ↔ ∀ x : V, ∃ u ∈ U, ∃ v ∈ U, x ∈ stressInterval G u v := by
  simp only [IsStressSet, Set.eq_univ_iff_forall, mem_stressClosure]

/-- The full vertex set `Set.univ` is always a stress set. -/
theorem isStressSet_univ (G : SimpleGraph V) : IsStressSet G Set.univ :=
  isStressSet_iff.mpr fun x ↦
    ⟨x, Set.mem_univ x, x, Set.mem_univ x, left_mem_stressInterval (Reachable.refl x)⟩

/-- The **stress convex hull** `[U]` of `U : Set V`: the intersection of all stress-convex sets
containing `U`. -/
def stressHull (G : SimpleGraph V) (U : Set V) : Set V :=
  ⋂₀ {C : Set V | U ⊆ C ∧ IsStressConvex G C}

lemma stressHull_def (G : SimpleGraph V) (U : Set V) :
    stressHull G U = ⋂₀ {C : Set V | U ⊆ C ∧ IsStressConvex G C} := rfl

/-- Every set `U` is contained in its stress convex hull `[U]`. -/
theorem subset_stressHull (G : SimpleGraph V) (U : Set V) : U ⊆ stressHull G U :=
  fun _ hx _ hC ↦ hC.1 hx

/-- The stress convex hull `[U]` is stress convex. -/
theorem isStressConvex_stressHull (G : SimpleGraph V) (U : Set V) :
    IsStressConvex G (stressHull G U) :=
  isStressConvex_sInter fun _ hC ↦ hC.2

/-- `[U]` is the smallest stress-convex set containing `U`. -/
theorem stressHull_minimal {G : SimpleGraph V} {U C : Set V}
    (hUC : U ⊆ C) (hC : IsStressConvex G C) : stressHull G U ⊆ C :=
  fun _ hx ↦ hx C ⟨hUC, hC⟩

/-- If `U` is stress convex, then `[U] = U`. -/
theorem IsStressConvex.stressHull_eq {G : SimpleGraph V} {U : Set V} (hU : IsStressConvex G U) :
    stressHull G U = U :=
  Set.Subset.antisymm (stressHull_minimal Set.Subset.rfl hU) (subset_stressHull G U)

/-- `S_G[U] ⊆ [U]` for every `U : Set V`. -/
theorem stressClosure_subset_stressHull (G : SimpleGraph V) (U : Set V) :
    stressClosure G U ⊆ stressHull G U :=
  (isStressConvex_iff_stressClosure_subset.mp (isStressConvex_stressHull G U)).trans'
    (by
      intro x hx
      obtain ⟨u, hu, v, hv, hxu⟩ := mem_stressClosure.mp hx
      exact mem_stressClosure.mpr ⟨u, subset_stressHull G U hu, v, subset_stressHull G U hv, hxu⟩)

/-- A subset `U : Set V` is a **stress hull set** of `G` if `[U] = Set.univ`. -/
def IsStressHullSet (G : SimpleGraph V) (U : Set V) : Prop :=
  stressHull G U = Set.univ

lemma isStressHullSet_def (G : SimpleGraph V) (U : Set V) :
    IsStressHullSet G U = (stressHull G U = Set.univ) := rfl

@[simp, grind =]
lemma isStressHullSet_iff {G : SimpleGraph V} {U : Set V} :
    IsStressHullSet G U ↔ stressHull G U = Set.univ := Iff.rfl

/-- Every stress set is a stress hull set. -/
theorem IsStressSet.isStressHullSet {G : SimpleGraph V} {U : Set V} (hU : IsStressSet G U) :
    IsStressHullSet G U :=
  Set.eq_univ_of_univ_subset (hU ▸ stressClosure_subset_stressHull G U)

/-- A vertex `v` is **s-extreme in `K`** if `v ∈ K` and `K \ {v}` is stress convex in `G`. -/
def IsStressExtremeIn (G : SimpleGraph V) (K : Set V) (v : V) : Prop :=
  v ∈ K ∧ IsStressConvex G (K \ {v})

lemma isStressExtremeIn_def (G : SimpleGraph V) (K : Set V) (v : V) :
    IsStressExtremeIn G K v = (v ∈ K ∧ IsStressConvex G (K \ {v})) := rfl

@[simp, grind =]
lemma isStressExtremeIn_iff {G : SimpleGraph V} {K : Set V} {v : V} :
    IsStressExtremeIn G K v ↔ v ∈ K ∧ IsStressConvex G (K \ {v}) := Iff.rfl

/-- A vertex `v` of `G` is **stress extreme** (**s-extreme**) if `V(G) \ {v}` is stress convex. -/
def IsStressExtreme (G : SimpleGraph V) (v : V) : Prop :=
  IsStressExtremeIn G Set.univ v

lemma isStressExtreme_def (G : SimpleGraph V) (v : V) :
    IsStressExtreme G v = IsStressExtremeIn G Set.univ v := rfl

@[simp, grind =]
lemma isStressExtreme_iff {G : SimpleGraph V} {v : V} :
    IsStressExtreme G v ↔ IsStressConvex G ({v}ᶜ) := by
  simp [IsStressExtreme, Set.compl_eq_univ_sdiff]

/-- The set `Ext_s(G)` of all s-extreme vertices of `G`. -/
def stressExtremeSet (G : SimpleGraph V) : Set V :=
  {v : V | IsStressExtreme G v}

lemma stressExtremeSet_def (G : SimpleGraph V) :
    stressExtremeSet G = {v : V | IsStressExtreme G v} := rfl

@[simp, grind =]
lemma mem_stressExtremeSet {G : SimpleGraph V} {v : V} :
    v ∈ stressExtremeSet G ↔ IsStressExtreme G v := Iff.rfl

/-- Every s-extreme vertex of `G` belongs to every stress hull set of `G`. -/
theorem stressExtremeSet_subset_of_isStressHullSet {G : SimpleGraph V} {U : Set V}
    (hU : IsStressHullSet G U) : stressExtremeSet G ⊆ U := by
  intro v hv
  by_contra hnv
  have hsub : U ⊆ ({v}ᶜ : Set V) := fun u hu hvu ↦ hnv (hvu ▸ hu)
  have hhull := stressHull_minimal hsub (isStressExtreme_iff.mp hv)
  rw [hU] at hhull
  exact hhull (Set.mem_univ v) rfl

/-- Every s-extreme vertex of `G` belongs to every stress set of `G`. -/
theorem stressExtremeSet_subset_of_isStressSet {G : SimpleGraph V} {U : Set V}
    (hU : IsStressSet G U) : stressExtremeSet G ⊆ U :=
  stressExtremeSet_subset_of_isStressHullSet hU.isStressHullSet

end StressConvexity

/-! ### 3. Stress Number, Stress Hull Number, and Fundamental Inequalities -/

section Invariants

variable {V : Type*}

/-- The **stress number** `sn(G)` of a finite simple graph `G`: the minimum cardinality of a
stress set of `G`. -/
noncomputable def stressNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset V, IsStressSet G (U : Set V) ∧ U.card = k}

lemma stressNumber_def (G : SimpleGraph V) :
    stressNumber G =
      sInf {k : ℕ | ∃ U : Finset V, IsStressSet G (U : Set V) ∧ U.card = k} := rfl

/-- The **stress hull number** `sh(G)` of a finite simple graph `G`: the minimum cardinality of a
stress hull set of `G`. -/
noncomputable def stressHullNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset V, IsStressHullSet G (U : Set V) ∧ U.card = k}

lemma stressHullNumber_def (G : SimpleGraph V) :
    stressHullNumber G =
      sInf {k : ℕ | ∃ U : Finset V, IsStressHullSet G (U : Set V) ∧ U.card = k} := rfl

/-- For any finite simple graph `G`, there exists a stress set of cardinality `sn(G)`. -/
theorem exists_isStressSet_card_eq_stressNumber [Finite V] (G : SimpleGraph V) :
    ∃ U : Finset V, IsStressSet G (U : Set V) ∧ U.card = stressNumber G := by
  let _ := Fintype.ofFinite V
  refine Nat.sInf_mem (s := {k : ℕ | ∃ U : Finset V, IsStressSet G (U : Set V) ∧ U.card = k}) ?_
  exact ⟨Fintype.card V, Finset.univ, by rw [Finset.coe_univ]; exact isStressSet_univ G,
    Finset.card_univ⟩

/-- For any finite simple graph `G`, there exists a stress hull set of cardinality `sh(G)`. -/
theorem exists_isStressHullSet_card_eq_stressHullNumber [Finite V] (G : SimpleGraph V) :
    ∃ U : Finset V, IsStressHullSet G (U : Set V) ∧ U.card = stressHullNumber G := by
  let _ := Fintype.ofFinite V
  refine Nat.sInf_mem
    (s := {k : ℕ | ∃ U : Finset V, IsStressHullSet G (U : Set V) ∧ U.card = k}) ?_
  refine ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
  rw [Finset.coe_univ]
  exact (isStressSet_univ G).isStressHullSet

/-- Upper bound on `sn(G)` from any stress set `U`. -/
theorem stressNumber_le_card_of_isStressSet {G : SimpleGraph V} {U : Finset V}
    (hU : IsStressSet G (U : Set V)) : stressNumber G ≤ U.card :=
  Nat.sInf_le ⟨U, hU, rfl⟩

/-- Upper bound on `sh(G)` from any stress hull set `U`. -/
theorem stressHullNumber_le_card_of_isStressHullSet {G : SimpleGraph V} {U : Finset V}
    (hU : IsStressHullSet G (U : Set V)) : stressHullNumber G ≤ U.card :=
  Nat.sInf_le ⟨U, hU, rfl⟩

/-- Lower bound `|Ext_s(G)| ≤ sh(G)`. -/
theorem card_stressExtremeSet_le_stressHullNumber [Finite V] (G : SimpleGraph V) :
    (stressExtremeSet G).ncard ≤ stressHullNumber G := by
  obtain ⟨U, hU, hcard⟩ := exists_isStressHullSet_card_eq_stressHullNumber G
  rw [← hcard, ← Set.ncard_coe_finset U]
  exact Set.ncard_le_ncard (stressExtremeSet_subset_of_isStressHullSet hU)

/-- Fundamental inequality `sh(G) ≤ sn(G)`. -/
theorem stressHullNumber_le_stressNumber [Finite V] (G : SimpleGraph V) :
    stressHullNumber G ≤ stressNumber G := by
  obtain ⟨U, hU, hcard⟩ := exists_isStressSet_card_eq_stressNumber G
  rw [← hcard]
  exact stressHullNumber_le_card_of_isStressHullSet hU.isStressHullSet

/-- Upper bound `sn(G) ≤ |V(G)|`. -/
theorem stressNumber_le_card [Fintype V] (G : SimpleGraph V) :
    stressNumber G ≤ Fintype.card V := by
  have h := stressNumber_le_card_of_isStressSet (G := G) (U := Finset.univ)
    (by rw [Finset.coe_univ]; exact isStressSet_univ G)
  simpa using h

/-- For any nontrivial finite simple graph `G`, `2 ≤ sh(G)`. -/
theorem two_le_stressHullNumber [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ stressHullNumber G := by
  obtain ⟨U, hU, hcard⟩ := exists_isStressHullSet_card_eq_stressHullNumber G
  rw [← hcard]
  by_contra hlt
  have hle : U.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨v, hv⟩
  have hsub : (U : Set V) ⊆ {v} := by simpa using Finset.coe_subset.mpr hv
  have hhull := stressHull_minimal hsub (isStressConvex_singleton G v)
  rw [hU] at hhull
  obtain ⟨w, hwv⟩ := exists_ne v
  exact hwv (hhull (Set.mem_univ w))

end Invariants

end Papers.arxiv_2502_09153
