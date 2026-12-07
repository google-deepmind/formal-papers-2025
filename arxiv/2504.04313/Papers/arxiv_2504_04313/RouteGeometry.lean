module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Z. Feng, "The Math Teaching Atlas:
   Trails, Anchors, and Compass in Action", arXiv:2504.04313 (v3),
   https://arxiv.org/abs/2504.04313v3, DOI: https://doi.org/10.5642/jhummath.ZXTF5739. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04313.RouteGraph
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Closure
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Route Geometry: Geodesics, Anchor Distance, Intervals, Closure, and Free Category

This module formalizes the geometric theory of pedagogical route graphs from Sections 4.1 and 4.3
and the free-category remark in the Conclusion of Ivan Z. Feng, *The Math Teaching Atlas: Trails,
Anchors, and Compass in Action* (`arXiv:2504.04313v3`), under standard Lean axioms:

1. **Geodesic structure**: directed route distance `routeDist` valued in `ℕ∞`, geodesic walks
   `IsGeodesic`, existence of geodesics (`exists_geodesic`), and additivity of route length
   (`length_comp_eq_add`, `routeway_length_comp_eq_add`).
2. **Anchor distance, base-field extension, and knowledge filtrations**: `anchorDist`,
   `anchorDist_enlarge`, `routeDist_mono_base`, `IsKnowledgeFiltration`, and
   `antitone_routeDist_of_filtration`.
3. **Triangle inequality and optimal substructure**: `routeDist_triangle`, `IsGeodesic.comp_left`,
   `IsGeodesic.comp_right`, and `IsGeodesic.of_comp`.
4. **Route intervals, anchor excess, and waypoint hierarchy**: `routeInterval`,
   `mem_routeInterval_iff_exists_geodesic`, `anchorExcess`, `anchorExcess_eq_zero_iff`,
   `IsPerfectWaypoint`, `IsEssentialWaypoint`, and `IsEssentialWaypoint.isPerfect`.
5. **`B`-closure of anchors**: `anchorClosure`, `subset_anchorClosure`, `anchorClosure_mono`,
   `anchorClosure_idem`, and the bundled `ClosureOperator (Set W)` (`anchorClosureOperator`).
6. **Free-category bridge**: identification of morphisms in
   `CategoryTheory.Paths (RouteGraph W singleStep B)` with directed paths in `Γ_B`
   (`freeCategoryHomEquiv`, `freeCategory_id_eq_nil`, `freeCategory_comp_eq_comp`).
7. **Intended-domain non-vacuity and sharpness witnesses** (`SchoolExample` on `Fin 7`): unique
   geodesic vs. detour, directed asymmetry, essential/perfect waypoints with zero excess, positive
   detour excess, a diamond separating perfect from essential waypoints, strict drop under
   base-field extension, and strict expansion of `anchorClosure`.

## Source correspondence

- `main.tex` (`arXiv:2504.04313v3`):
  - Section 4.1: `\label{def:geodesic}` (`routeDist`,
    `IsGeodesic`), `\label{lem:geodesic-existence}` (`exists_geodesic`),
    `\label{lem:length-additive}` (`length_comp_eq_add`, `routeway_length_comp_eq_add`).
  - Section 4.3: `\label{def:anchor-distance}` (`anchorDist`,
    `exists_eq_anchorDist`), `\label{lem:anchor-enlarge}` (`anchorDist_enlarge`),
    `\eqref{eq:dandl}` (`routeDist_le_length`), `\label{lem:extension}` (`routeDist_mono_base`),
    knowledge filtration (`IsKnowledgeFiltration`, `antitone_routeDist_of_filtration`),
    `\label{lem:triangle}` (`routeDist_triangle`), `\label{thm:subroute}` (`IsGeodesic.comp_left`,
    `IsGeodesic.comp_right`, `IsGeodesic.of_comp`), `\label{def:route-interval}`
    (`routeInterval`), `\label{thm:route-interval}` (`mem_routeInterval_iff_exists_geodesic`),
    `\label{def:anchor-excess}` (`anchorExcess`, `routeDist_toNat_le_add`),
    `\label{cor:anchor-excess-zero}` (`anchorExcess_eq_zero_iff`), `\label{def:anchor-types}`
    (`IsPerfectWaypoint`, `IsEssentialWaypoint`), `\label{lem:anchor-hierarchy}`
    (`IsEssentialWaypoint.isPerfect`), `\label{def:closure}` (`anchorClosure`),
    `\label{lem:closure}` (`subset_anchorClosure`, `anchorClosure_mono`, `anchorClosure_idem`,
    `anchorClosureOperator`).
  - Conclusion (free-category note): `freeCategoryHomEquiv`, `freeCategory_id_eq_nil`,
    `freeCategory_comp_eq_comp`, `freeCategory_of_map_eq_toPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04313

universe u v

/-! ### Route Distance and Geodesic Routeways -/

section GeodesicStructure

variable {W : Type u} {T : Type v}

/-- Directed route distance from `a` to `b` in the route graph `Γ_B`, valued in `ℕ∞`: the minimum
length of a directed walk in `Γ_B` from `a` to `b`, or `⊤` if no such walk exists. -/
noncomputable def routeDist (singleStep : T → W → W → Prop) (B : Set T) (a b : W) : ℕ∞ :=
  ⨅ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
    (RouteGraph.equiv.symm b), (γ.length : ℕ∞)

theorem routeDist_def (singleStep : T → W → W → Prop) (B : Set T) (a b : W) :
    routeDist singleStep B a b =
      ⨅ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b), (γ.length : ℕ∞) := by rfl

/-- Every directed walk in `Γ_B` from `a` to `b` upper-bounds `routeDist singleStep B a b`. -/
theorem routeDist_le_length {singleStep : T → W → W → Prop} {B : Set T} {a b : W}
    (γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)) :
    routeDist singleStep B a b ≤ (γ.length : ℕ∞) :=
  iInf_le (fun η : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
    (RouteGraph.equiv.symm b) ↦ (η.length : ℕ∞)) γ

theorem le_routeDist_iff (singleStep : T → W → W → Prop) (B : Set T) (a b : W) (n : ℕ∞) :
    n ≤ routeDist singleStep B a b ↔
      ∀ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b), n ≤ (γ.length : ℕ∞) :=
  le_iInf_iff

theorem routeDist_lt_top_iff_nonempty (singleStep : T → W → W → Prop) (B : Set T) (a b : W) :
    routeDist singleStep B a b < ⊤ ↔
      Nonempty (Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b)) :=
  ENat.iInf_natCast_lt_top

theorem routeDist_eq_top_iff_isEmpty (singleStep : T → W → W → Prop) (B : Set T) (a b : W) :
    routeDist singleStep B a b = ⊤ ↔
      IsEmpty (Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b)) :=
  ENat.iInf_natCast_eq_top

@[simp]
theorem routeDist_self (singleStep : T → W → W → Prop) (B : Set T) (a : W) :
    routeDist singleStep B a a = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using routeDist_le_length (singleStep := singleStep) (B := B)
    (Quiver.Path.nil : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm a))

private theorem eq_of_path_length_eq_zero {singleStep : T → W → W → Prop} {B : Set T}
    {x y : RouteGraph W singleStep B} (γ : Quiver.Path x y) (hγ : γ.length = 0) : x = y := by
  cases γ with
  | nil => rfl
  | cons _ _ => simp at hγ

theorem routeDist_eq_zero_iff (singleStep : T → W → W → Prop) (B : Set T) (a b : W) :
    routeDist singleStep B a b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [routeDist_def, ENat.iInf_eq_zero] at h
    rcases h with ⟨γ, hγ⟩
    exact RouteGraph.equiv.symm.injective (eq_of_path_length_eq_zero γ (Nat.cast_eq_zero.mp hγ))
  · rintro rfl
    exact routeDist_self singleStep B a

/-- A directed walk `γ` in `Γ_B` from `a` to `b` is geodesic if its length realizes
`routeDist singleStep B a b`. -/
def IsGeodesic (singleStep : T → W → W → Prop) (B : Set T) {a b : W}
    (γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)) : Prop :=
  (γ.length : ℕ∞) = routeDist singleStep B a b

theorem isGeodesic_def (singleStep : T → W → W → Prop) (B : Set T) {a b : W}
    (γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)) :
    IsGeodesic singleStep B γ ↔ (γ.length : ℕ∞) = routeDist singleStep B a b :=
  Iff.rfl

theorem isGeodesic_iff_le (singleStep : T → W → W → Prop) (B : Set T) {a b : W}
    (γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)) :
    IsGeodesic singleStep B γ ↔ (γ.length : ℕ∞) ≤ routeDist singleStep B a b :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (routeDist_le_length γ)⟩

theorem isGeodesic_iff_forall_le (singleStep : T → W → W → Prop) (B : Set T) {a b : W}
    (γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)) :
    IsGeodesic singleStep B γ ↔
      ∀ η : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b), γ.length ≤ η.length := by
  rw [isGeodesic_iff_le, le_routeDist_iff]
  exact forall_congr' fun _ ↦ WithTop.coe_le_coe

theorem IsGeodesic.length_eq {singleStep : T → W → W → Prop} {B : Set T} {a b : W}
    {γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)}
    (hγ : IsGeodesic singleStep B γ) : (γ.length : ℕ∞) = routeDist singleStep B a b :=
  hγ

@[simp]
theorem isGeodesic_nil (singleStep : T → W → W → Prop) (B : Set T) (a : W) :
    IsGeodesic singleStep B
      (Quiver.Path.nil : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm a)) := by
  simp [isGeodesic_def]

/-- **Existence of geodesics**: whenever the directed route distance from `a` to `b` is finite,
well-ordering on `ℕ` yields a geodesic walk from `a` to `b` in `Γ_B`. -/
theorem exists_geodesic {singleStep : T → W → W → Prop} {B : Set T} {a b : W}
    (hfin : routeDist singleStep B a b < ⊤) :
    ∃ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b), IsGeodesic singleStep B γ := by
  have _ : Nonempty (Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)) :=
    (routeDist_lt_top_iff_nonempty singleStep B a b).1 hfin
  exact ENat.exists_eq_iInf
    (fun γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b) ↦ (γ.length : ℕ∞))

/-- **Additivity of route length** in `Γ_B`: diagrammatic concatenation `γ₁.comp γ₂` of walks
`γ₁ : a ⟶* b` and `γ₂ : b ⟶* c` has length `γ₁.length + γ₂.length`. -/
theorem length_comp_eq_add {singleStep : T → W → W → Prop} {B : Set T}
    {a b c : RouteGraph W singleStep B} (γ₁ : Quiver.Path a b) (γ₂ : Quiver.Path b c) :
    (γ₁.comp γ₂).length = γ₁.length + γ₂.length :=
  Quiver.Path.length_comp γ₁ γ₂

/-- **Additivity of route length** for general `Routeway`s in `UniversalRouteQuiver W T`. -/
theorem routeway_length_comp_eq_add {a b c : UniversalRouteQuiver W T}
    (γ₁ : Routeway W T a b) (γ₂ : Routeway W T b c) :
    (γ₁.comp γ₂).length = γ₁.length + γ₂.length :=
  Quiver.Path.length_comp γ₁ γ₂

end GeodesicStructure

/-! ### Anchor Distance, Base-Field Extension, and Knowledge Filtrations -/

section AnchorDistanceAndExtension

variable {W : Type u} {T : Type v}

/-- Directed **anchor distance** from an anchor set `S` to a waypoint `x`, defined as the infimum
in `ℕ∞` of `routeDist singleStep B s x` over `s ∈ S`. -/
noncomputable def anchorDist (singleStep : T → W → W → Prop) (B : Set T)
    (S : Set W) (x : W) : ℕ∞ :=
  ⨅ s ∈ S, routeDist singleStep B s x

theorem anchorDist_def (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) (x : W) :
    anchorDist singleStep B S x = ⨅ s ∈ S, routeDist singleStep B s x := by rfl

theorem anchorDist_le {singleStep : T → W → W → Prop} {B : Set T} {S : Set W} {s : W}
    (hs : s ∈ S) (x : W) : anchorDist singleStep B S x ≤ routeDist singleStep B s x :=
  biInf_le (fun t ↦ routeDist singleStep B t x) hs

theorem le_anchorDist_iff (singleStep : T → W → W → Prop) (B : Set T) (S : Set W)
    (x : W) (n : ℕ∞) :
    n ≤ anchorDist singleStep B S x ↔ ∀ s ∈ S, n ≤ routeDist singleStep B s x :=
  le_iInf₂_iff

@[simp]
theorem anchorDist_empty (singleStep : T → W → W → Prop) (B : Set T) (x : W) :
    anchorDist singleStep B ∅ x = ⊤ := by
  simp [anchorDist_def]

/-- When `S` is nonempty, the infimum defining `anchorDist` is attained by some `s ∈ S`. -/
theorem exists_eq_anchorDist {singleStep : T → W → W → Prop} {B : Set T} {S : Set W}
    (hS : S.Nonempty) (x : W) :
    ∃ s ∈ S, routeDist singleStep B s x = anchorDist singleStep B S x := by
  have _ : Nonempty S := hS.to_subtype
  obtain ⟨⟨s, hs⟩, hmin⟩ := ENat.exists_eq_iInf fun t : S ↦ routeDist singleStep B t.1 x
  exact ⟨s, hs, by simpa [anchorDist_def, iInf_subtype'] using hmin⟩

/-- **More anchors never increase anchor distance**: `S ⊆ S'` implies
`anchorDist singleStep B S' x ≤ anchorDist singleStep B S x`. -/
theorem anchorDist_enlarge {singleStep : T → W → W → Prop} {B : Set T} {S S' : Set W}
    (hSS' : S ⊆ S') (x : W) :
    anchorDist singleStep B S' x ≤ anchorDist singleStep B S x :=
  biInf_mono hSS'

/-- **Base-field extension shrinks route distance**: enlarging the pedagogical base field from `B`
to `B'` (`B ⊆ B'`) never increases directed route distance. -/
theorem routeDist_mono_base {singleStep : T → W → W → Prop} {B B' : Set T} (hBB' : B ⊆ B')
    (a b : W) : routeDist singleStep B' a b ≤ routeDist singleStep B a b := by
  by_cases htop : routeDist singleStep B a b = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨γ, hγ⟩ := exists_geodesic (lt_top_iff_ne_top.2 htop)
    let γ' : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B')
        (RouteGraph.equiv.symm b) :=
      (RouteGraph.inclusionPrefunctor hBB').mapPath γ
    calc
      routeDist singleStep B' a b ≤ (γ'.length : ℕ∞) := routeDist_le_length γ'
      _ = (γ.length : ℕ∞) :=
        congrArg (Nat.cast (R := ℕ∞)) (RouteGraph.length_mapPath_inclusionPrefunctor hBB' γ)
      _ = routeDist singleStep B a b := hγ.length_eq

/-- A **knowledge filtration** is a monotone increasing sequence of pedagogical base fields
`B 0 ⊆ B 1 ⊆ ⋯`. -/
abbrev IsKnowledgeFiltration {T : Type v} (B : ℕ → Set T) : Prop :=
  Monotone B

/-- Along a knowledge filtration, directed route distance between fixed waypoints is antitone. -/
theorem antitone_routeDist_of_filtration {singleStep : T → W → W → Prop} {B : ℕ → Set T}
    (hB : IsKnowledgeFiltration B) (a b : W) :
    Antitone fun t ↦ routeDist singleStep (B t) a b :=
  fun _ _ hst ↦ routeDist_mono_base (hB hst) a b

end AnchorDistanceAndExtension

/-! ### Triangle Inequality and Optimal Substructure of Geodesics -/

section TriangleAndSubstructure

variable {W : Type u} {T : Type v}

/-- **Triangle inequality** for directed route distance in `Γ_B`: for any waypoints `a, b, c`,
`routeDist singleStep B a c ≤ routeDist singleStep B a b + routeDist singleStep B b c`. -/
theorem routeDist_triangle (singleStep : T → W → W → Prop) (B : Set T) (a b c : W) :
    routeDist singleStep B a c ≤ routeDist singleStep B a b + routeDist singleStep B b c := by
  by_cases hab : routeDist singleStep B a b = ⊤
  · rw [hab, top_add]; exact le_top
  · by_cases hbc : routeDist singleStep B b c = ⊤
    · rw [hbc, add_top]; exact le_top
    · obtain ⟨γ₁, hγ₁⟩ := exists_geodesic (lt_top_iff_ne_top.2 hab)
      obtain ⟨γ₂, hγ₂⟩ := exists_geodesic (lt_top_iff_ne_top.2 hbc)
      calc
        routeDist singleStep B a c ≤ ((γ₁.comp γ₂).length : ℕ∞) :=
          routeDist_le_length (γ₁.comp γ₂)
        _ = (γ₁.length : ℕ∞) + (γ₂.length : ℕ∞) := by rw [length_comp_eq_add, Nat.cast_add]
        _ = routeDist singleStep B a b + routeDist singleStep B b c := by
          rw [hγ₁.length_eq, hγ₂.length_eq]

/-- Left subroute optimality: the prefix `γ₁` of a geodesic walk `γ₁.comp γ₂` is geodesic. -/
theorem IsGeodesic.comp_left {singleStep : T → W → W → Prop} {B : Set T} {a b c : W}
    {γ₁ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)}
    {γ₂ : Quiver.Path (RouteGraph.equiv.symm b : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm c)}
    (h : IsGeodesic singleStep B (γ₁.comp γ₂)) : IsGeodesic singleStep B γ₁ := by
  rw [isGeodesic_iff_forall_le]
  intro γ₁'
  have hle := (isGeodesic_iff_forall_le singleStep B _).1 h (γ₁'.comp γ₂)
  rw [length_comp_eq_add, length_comp_eq_add] at hle
  exact Nat.le_of_add_le_add_right hle

/-- Right subroute optimality: the suffix `γ₂` of a geodesic walk `γ₁.comp γ₂` is geodesic. -/
theorem IsGeodesic.comp_right {singleStep : T → W → W → Prop} {B : Set T} {a b c : W}
    {γ₁ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)}
    {γ₂ : Quiver.Path (RouteGraph.equiv.symm b : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm c)}
    (h : IsGeodesic singleStep B (γ₁.comp γ₂)) : IsGeodesic singleStep B γ₂ := by
  rw [isGeodesic_iff_forall_le]
  intro γ₂'
  have hle := (isGeodesic_iff_forall_le singleStep B _).1 h (γ₁.comp γ₂')
  rw [length_comp_eq_add, length_comp_eq_add] at hle
  exact Nat.le_of_add_le_add_left hle

/-- **Optimal substructure of geodesics**: if `γ₁.comp γ₂` is geodesic in `Γ_B`, then both
subroutes `γ₁` and `γ₂` are geodesic. -/
theorem IsGeodesic.of_comp {singleStep : T → W → W → Prop} {B : Set T} {a b c : W}
    {γ₁ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm b)}
    {γ₂ : Quiver.Path (RouteGraph.equiv.symm b : RouteGraph W singleStep B)
      (RouteGraph.equiv.symm c)}
    (h : IsGeodesic singleStep B (γ₁.comp γ₂)) :
    IsGeodesic singleStep B γ₁ ∧ IsGeodesic singleStep B γ₂ :=
  ⟨h.comp_left, h.comp_right⟩

end TriangleAndSubstructure

/-! ### Route Intervals, Anchor Excess, and Perfect vs. Essential Waypoints -/

section IntervalsExcessAndWaypoints

variable {W : Type u} {T : Type v}

/-- The **route interval** from `a` to `b` in `Γ_B`: waypoints `f` achieving equality in the
directed triangle inequality `routeDist a b = routeDist a f + routeDist f b`. -/
def routeInterval (singleStep : T → W → W → Prop) (B : Set T) (a b : W) : Set W :=
  { f : W | routeDist singleStep B a b = routeDist singleStep B a f + routeDist singleStep B f b }

theorem routeInterval_def (singleStep : T → W → W → Prop) (B : Set T) (a b : W) :
    routeInterval singleStep B a b =
      { f : W |
        routeDist singleStep B a b =
          routeDist singleStep B a f + routeDist singleStep B f b } := by rfl

@[simp]
theorem mem_routeInterval_iff (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) :
    f ∈ routeInterval singleStep B a b ↔
      routeDist singleStep B a b = routeDist singleStep B a f + routeDist singleStep B f b :=
  Iff.rfl

/-- **Interval characterization of perfect anchors**: when `routeDist singleStep B a b < ⊤`, a
waypoint `f` lies in `routeInterval singleStep B a b` if and only if some geodesic walk from `a`
to `b` in `Γ_B` passes through `f`. -/
theorem mem_routeInterval_iff_exists_geodesic {singleStep : T → W → W → Prop} {B : Set T}
    {a b f : W} (hfin : routeDist singleStep B a b < ⊤) :
    f ∈ routeInterval singleStep B a b ↔
      ∃ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b),
        IsGeodesic singleStep B γ ∧ RouteGraph.equiv.symm f ∈ γ.vertices := by
  constructor
  · intro hf
    rw [mem_routeInterval_iff] at hf
    obtain ⟨haf, hfb⟩ := ENat.add_lt_top.1 (hf ▸ hfin)
    obtain ⟨γ₁, hγ₁⟩ := exists_geodesic haf
    obtain ⟨γ₂, hγ₂⟩ := exists_geodesic hfb
    refine ⟨γ₁.comp γ₂, ?_, ?_⟩
    · rw [isGeodesic_def, length_comp_eq_add, Nat.cast_add, hγ₁.length_eq, hγ₂.length_eq, ← hf]
    · rw [Quiver.Path.vertices_comp]
      exact List.mem_append_right _ γ₂.start_mem_vertices
  · rintro ⟨γ, hγ, hf⟩
    obtain ⟨γ₁, γ₂, rfl⟩ := γ.exists_eq_comp_of_mem_vertices hf
    obtain ⟨hγ₁, hγ₂⟩ := hγ.of_comp
    rw [mem_routeInterval_iff, ← hγ.length_eq, length_comp_eq_add, Nat.cast_add,
      hγ₁.length_eq, hγ₂.length_eq]

/-- The **anchor excess** of a waypoint `f` relative to `(a, b)`, measuring the detour incurred
by routing from `a` to `b` through `f` when all three route distances are finite. -/
noncomputable def anchorExcess (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) : ℕ :=
  (routeDist singleStep B a f).toNat + (routeDist singleStep B f b).toNat -
    (routeDist singleStep B a b).toNat

theorem anchorExcess_def (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) :
    anchorExcess singleStep B a b f =
      (routeDist singleStep B a f).toNat + (routeDist singleStep B f b).toNat -
        (routeDist singleStep B a b).toNat := by rfl

/-- Natural-number form of the triangle inequality guarding the subtraction in `anchorExcess`:
when `routeDist a f < ⊤` and `routeDist f b < ⊤`, we have
`(routeDist a b).toNat ≤ (routeDist a f).toNat + (routeDist f b).toNat`. -/
theorem routeDist_toNat_le_add {singleStep : T → W → W → Prop} {B : Set T} {a b f : W}
    (haf : routeDist singleStep B a f < ⊤) (hfb : routeDist singleStep B f b < ⊤) :
    (routeDist singleStep B a b).toNat ≤
      (routeDist singleStep B a f).toNat + (routeDist singleStep B f b).toNat := by
  have htri := routeDist_triangle singleStep B a f b
  have hab : routeDist singleStep B a b < ⊤ :=
    lt_of_le_of_lt htri (ENat.add_lt_top.2 ⟨haf, hfb⟩)
  rw [← ENat.natCast_toNat hab.ne, ← ENat.natCast_toNat haf.ne, ← ENat.natCast_toNat hfb.ne,
    ← Nat.cast_add] at htri
  exact WithTop.coe_le_coe.1 htri

/-- **Zero-excess criterion**: when the three distances `d(a, b)`, `d(a, f)`, and `d(f, b)` are
finite, `anchorExcess` vanishes iff `f ∈ routeInterval singleStep B a b`. -/
theorem anchorExcess_eq_zero_iff {singleStep : T → W → W → Prop} {B : Set T} {a b f : W}
    (hab : routeDist singleStep B a b < ⊤)
    (haf : routeDist singleStep B a f < ⊤)
    (hfb : routeDist singleStep B f b < ⊤) :
    anchorExcess singleStep B a b f = 0 ↔ f ∈ routeInterval singleStep B a b := by
  have hle := routeDist_toNat_le_add haf hfb
  rw [anchorExcess_def, Nat.sub_eq_zero_iff_le, mem_routeInterval_iff]
  rw [← ENat.natCast_toNat hab.ne, ← ENat.natCast_toNat haf.ne, ← ENat.natCast_toNat hfb.ne,
    ← Nat.cast_add, ENat.natCast_inj]
  exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩

theorem anchorExcess_eq_zero_of_mem_routeInterval {singleStep : T → W → W → Prop} {B : Set T}
    {a b f : W} (hab : routeDist singleStep B a b < ⊤)
    (hf : f ∈ routeInterval singleStep B a b) :
    anchorExcess singleStep B a b f = 0 := by
  obtain ⟨haf, hfb⟩ := ENat.add_lt_top.1 (((mem_routeInterval_iff singleStep B a b f).1 hf) ▸ hab)
  exact (anchorExcess_eq_zero_iff hab haf hfb).2 hf

/-- A waypoint `f` is **perfect** for `(a, b)` in `Γ_B` if it belongs to `routeInterval`. -/
def IsPerfectWaypoint (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) : Prop :=
  f ∈ routeInterval singleStep B a b

theorem isPerfectWaypoint_def (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) :
    IsPerfectWaypoint singleStep B a b f ↔ f ∈ routeInterval singleStep B a b :=
  Iff.rfl

@[simp]
theorem isPerfectWaypoint_iff (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) :
    IsPerfectWaypoint singleStep B a b f ↔
      routeDist singleStep B a b = routeDist singleStep B a f + routeDist singleStep B f b :=
  Iff.rfl

/-- A waypoint `f` is **essential** for `(a, b)` in `Γ_B` if every geodesic walk from `a` to `b`
passes through `f`. -/
def IsEssentialWaypoint (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) : Prop :=
  ∀ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
    (RouteGraph.equiv.symm b),
    IsGeodesic singleStep B γ → RouteGraph.equiv.symm f ∈ γ.vertices

theorem isEssentialWaypoint_def (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) :
    IsEssentialWaypoint singleStep B a b f ↔
      ∀ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b),
        IsGeodesic singleStep B γ → RouteGraph.equiv.symm f ∈ γ.vertices :=
  Iff.rfl

@[simp]
theorem isEssentialWaypoint_iff (singleStep : T → W → W → Prop) (B : Set T) (a b f : W) :
    IsEssentialWaypoint singleStep B a b f ↔
      ∀ γ : Quiver.Path (RouteGraph.equiv.symm a : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm b),
        IsGeodesic singleStep B γ → RouteGraph.equiv.symm f ∈ γ.vertices :=
  Iff.rfl

/-- **Essential implies perfect**: when `routeDist singleStep B a b < ⊤`, every essential waypoint
for `(a, b)` is also perfect for `(a, b)`. -/
theorem IsEssentialWaypoint.isPerfect {singleStep : T → W → W → Prop} {B : Set T}
    {a b f : W} (hfin : routeDist singleStep B a b < ⊤)
    (hess : IsEssentialWaypoint singleStep B a b f) :
    IsPerfectWaypoint singleStep B a b f := by
  obtain ⟨γ, hγ⟩ := exists_geodesic hfin
  exact (mem_routeInterval_iff_exists_geodesic hfin).2 ⟨γ, hγ, hess γ hγ⟩

end IntervalsExcessAndWaypoints

/-! ### `B`-Closure of Anchors and `ClosureOperator` -/

section AnchorClosure

variable {W : Type u} {T : Type v}

/-- The **`B`-closure** of an anchor set `S : Set W`: all waypoints reachable from at least one
anchor `s ∈ S` by a finite directed walk in `Γ_B`. -/
def anchorClosure (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) : Set W :=
  { x : W | ∃ s ∈ S, Nonempty (Quiver.Path (RouteGraph.equiv.symm s : RouteGraph W singleStep B)
    (RouteGraph.equiv.symm x)) }

theorem anchorClosure_def (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) :
    anchorClosure singleStep B S =
      { x : W | ∃ s ∈ S, Nonempty (Quiver.Path
        (RouteGraph.equiv.symm s : RouteGraph W singleStep B) (RouteGraph.equiv.symm x)) } := by
  rfl

@[simp]
theorem mem_anchorClosure_iff (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) (x : W) :
    x ∈ anchorClosure singleStep B S ↔
      ∃ s ∈ S, Nonempty (Quiver.Path (RouteGraph.equiv.symm s : RouteGraph W singleStep B)
        (RouteGraph.equiv.symm x)) :=
  Iff.rfl

/-- A waypoint belongs to `anchorClosure singleStep B S` iff its anchor distance from `S` is
finite. -/
theorem mem_anchorClosure_iff_anchorDist_lt_top (singleStep : T → W → W → Prop) (B : Set T)
    (S : Set W) (x : W) :
    x ∈ anchorClosure singleStep B S ↔ anchorDist singleStep B S x < ⊤ := by
  rw [mem_anchorClosure_iff, anchorDist_def, iInf_lt_iff]
  constructor
  · rintro ⟨s, hs, hne⟩
    exact ⟨s, iInf_lt_iff.2 ⟨hs, (routeDist_lt_top_iff_nonempty singleStep B s x).2 hne⟩⟩
  · rintro ⟨s, hs⟩
    rcases iInf_lt_iff.1 hs with ⟨hsS, hlt⟩
    exact ⟨s, hsS, (routeDist_lt_top_iff_nonempty singleStep B s x).1 hlt⟩

/-- **Extensivity of `B`-closure**: every anchor belongs to its own `B`-closure via `nil`. -/
theorem subset_anchorClosure (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) :
    S ⊆ anchorClosure singleStep B S :=
  fun s hs ↦ ⟨s, hs, ⟨Quiver.Path.nil⟩⟩

/-- **Monotonicity of `B`-closure**: enlarging the anchor set can only enlarge its `B`-closure. -/
theorem anchorClosure_mono {singleStep : T → W → W → Prop} {B : Set T} {S S' : Set W}
    (hSS' : S ⊆ S') :
    anchorClosure singleStep B S ⊆ anchorClosure singleStep B S' := by
  rintro x ⟨s, hs, hγ⟩
  exact ⟨s, hSS' hs, hγ⟩

/-- **Idempotency of `B`-closure**: taking `anchorClosure` twice yields the same reachable set. -/
theorem anchorClosure_idem (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) :
    anchorClosure singleStep B (anchorClosure singleStep B S) = anchorClosure singleStep B S := by
  refine subset_antisymm ?_ (subset_anchorClosure singleStep B (anchorClosure singleStep B S))
  rintro x ⟨_, ⟨s, hs, ⟨γ₁⟩⟩, ⟨γ₂⟩⟩
  exact ⟨s, hs, ⟨γ₁.comp γ₂⟩⟩

/-- The `B`-closure bundled as a Mathlib `ClosureOperator (Set W)`. -/
def anchorClosureOperator (singleStep : T → W → W → Prop) (B : Set T) :
    ClosureOperator (Set W) :=
  ClosureOperator.mk' (anchorClosure singleStep B)
    (fun _ _ h ↦ anchorClosure_mono h)
    (subset_anchorClosure singleStep B)
    (fun S ↦ (anchorClosure_idem singleStep B S).le)

theorem anchorClosureOperator_def (singleStep : T → W → W → Prop) (B : Set T) :
    anchorClosureOperator singleStep B =
      ClosureOperator.mk' (anchorClosure singleStep B)
        (fun _ _ h ↦ anchorClosure_mono h)
        (subset_anchorClosure singleStep B)
        (fun S ↦ (anchorClosure_idem singleStep B S).le) := by rfl

@[simp]
theorem coe_anchorClosureOperator (singleStep : T → W → W → Prop) (B : Set T) (S : Set W) :
    anchorClosureOperator singleStep B S = anchorClosure singleStep B S := by rfl

end AnchorClosure

/-! ### Free-Category Formulation of the Route Graph -/

section FreeCategory

open CategoryTheory

variable {W : Type u} {T : Type v}

/-- Canonical equivalence identifying morphisms in the free category
`CategoryTheory.Paths (RouteGraph W singleStep B)` with directed walks in `Γ_B`. -/
def freeCategoryHomEquiv (singleStep : T → W → W → Prop) (B : Set T)
    (a b : RouteGraph W singleStep B) :
    ((Paths.of (RouteGraph W singleStep B)).obj a ⟶
      (Paths.of (RouteGraph W singleStep B)).obj b) ≃
    Quiver.Path a b where
  toFun f := f
  invFun γ := γ
  left_inv _ := rfl
  right_inv _ := rfl

theorem freeCategoryHomEquiv_def (singleStep : T → W → W → Prop) (B : Set T)
    (a b : RouteGraph W singleStep B) :
    freeCategoryHomEquiv singleStep B a b =
      { toFun := fun f ↦ f, invFun := fun γ ↦ γ,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl

/-- The identity morphism at a waypoint in the free category generated by `Γ_B` corresponds to the
empty routeway `Quiver.Path.nil`. -/
@[simp]
theorem freeCategory_id_eq_nil (singleStep : T → W → W → Prop) (B : Set T)
    (a : RouteGraph W singleStep B) :
    freeCategoryHomEquiv singleStep B a a
      (𝟙 ((Paths.of (RouteGraph W singleStep B)).obj a)) = Quiver.Path.nil := by rfl

/-- Composition of morphisms in the free category generated by `Γ_B` corresponds to path
concatenation `Quiver.Path.comp`. -/
@[simp]
theorem freeCategory_comp_eq_comp {singleStep : T → W → W → Prop} {B : Set T}
    {a b c : RouteGraph W singleStep B}
    (f : (Paths.of (RouteGraph W singleStep B)).obj a ⟶
      (Paths.of (RouteGraph W singleStep B)).obj b)
    (g : (Paths.of (RouteGraph W singleStep B)).obj b ⟶
      (Paths.of (RouteGraph W singleStep B)).obj c) :
    freeCategoryHomEquiv singleStep B a c (f ≫ g) =
      (freeCategoryHomEquiv singleStep B a b f).comp
        (freeCategoryHomEquiv singleStep B b c g) := by rfl

/-- Each atomic edge in `Γ_B` maps into the free category as its length-one path. -/
theorem freeCategory_of_map_eq_toPath {singleStep : T → W → W → Prop} {B : Set T}
    {a b : RouteGraph W singleStep B} (e : a ⟶ b) :
    freeCategoryHomEquiv singleStep B a b
      ((Paths.of (RouteGraph W singleStep B)).map e) = e.toPath := by rfl

end FreeCategory

/-! ### Intended-Domain Joint Non-Vacuity and Sharpness Witnesses -/

namespace SchoolExample

/-- Single-step transition relation on the 7-waypoint school-commute DAG (`0`: Home, `1`: Office,
`2`: Gate, `3`: School, `4`: Detour1, `5`: Detour2, `6`: Plaza) with 9 atomic trails (`0..7` in
`baseField`, plus express shortcut `8 : 0 → 2` in `extendedBaseField`). -/
def schoolStep (t : Fin 9) (a b : Fin 7) : Prop :=
  (t = 0 ∧ a = 0 ∧ b = 1) ∨ (t = 1 ∧ a = 1 ∧ b = 2) ∨ (t = 2 ∧ a = 2 ∧ b = 3) ∨
  (t = 3 ∧ a = 0 ∧ b = 4) ∨ (t = 4 ∧ a = 4 ∧ b = 5) ∨ (t = 5 ∧ a = 5 ∧ b = 2) ∨
  (t = 6 ∧ a = 1 ∧ b = 6) ∨ (t = 7 ∧ a = 4 ∧ b = 6) ∨ (t = 8 ∧ a = 0 ∧ b = 2)

theorem schoolStep_def (t : Fin 9) (a b : Fin 7) :
    schoolStep t a b ↔
      (t = 0 ∧ a = 0 ∧ b = 1) ∨ (t = 1 ∧ a = 1 ∧ b = 2) ∨ (t = 2 ∧ a = 2 ∧ b = 3) ∨
      (t = 3 ∧ a = 0 ∧ b = 4) ∨ (t = 4 ∧ a = 4 ∧ b = 5) ∨ (t = 5 ∧ a = 5 ∧ b = 2) ∨
      (t = 6 ∧ a = 1 ∧ b = 6) ∨ (t = 7 ∧ a = 4 ∧ b = 6) ∨ (t = 8 ∧ a = 0 ∧ b = 2) :=
  Iff.rfl

/-- Initial pedagogical base field excluding the express shortcut trail `8`. -/
def baseField : Set (Fin 9) := { t : Fin 9 | t ≠ 8 }

/-- Extended pedagogical base field adjoining the express shortcut trail `8`. -/
def extendedBaseField : Set (Fin 9) := Set.univ

theorem baseField_def : baseField = { t : Fin 9 | t ≠ 8 } := by rfl
theorem extendedBaseField_def : extendedBaseField = Set.univ := by rfl

@[simp] theorem mem_baseField_iff (t : Fin 9) : t ∈ baseField ↔ t ≠ 8 := Iff.rfl
@[simp] theorem mem_extendedBaseField (t : Fin 9) : t ∈ extendedBaseField := trivial

theorem baseField_subset_extendedBaseField : baseField ⊆ extendedBaseField :=
  Set.subset_univ baseField

private def baseEdge (t : Fin 9) (a b : Fin 7) (ht : t ≠ 8 := by decide)
    (h : schoolStep t a b := by simp [schoolStep_def]) :
    (RouteGraph.equiv.symm a : RouteGraph (Fin 7) schoolStep baseField) ⟶
      RouteGraph.equiv.symm b :=
  RouteGraph.homOfStep t ht h

private def extEdge (t : Fin 9) (a b : Fin 7)
    (h : schoolStep t a b := by simp [schoolStep_def]) :
    (RouteGraph.equiv.symm a : RouteGraph (Fin 7) schoolStep extendedBaseField) ⟶
      RouteGraph.equiv.symm b :=
  RouteGraph.homOfStep t trivial h

private theorem eq_of_equiv_eq {B : Set (Fin 9)} {x : RouteGraph (Fin 7) schoolStep B}
    {w : Fin 7} (h : RouteGraph.equiv x = w) : x = RouteGraph.equiv.symm w :=
  RouteGraph.equiv.injective (by simpa using h)

/-- Optimal 3-step geodesic `0 → 1 → 2 → 3` in `baseField`. -/
def optimalPath :
    Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (3 : Fin 7)) :=
  ((Quiver.Path.nil.cons (baseEdge 0 0 1)).cons (baseEdge 1 1 2)).cons (baseEdge 2 2 3)

/-- Longer 4-step detour `0 → 4 → 5 → 2 → 3` in `baseField`. -/
def detourPath :
    Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (3 : Fin 7)) :=
  (((Quiver.Path.nil.cons (baseEdge 3 0 4)).cons (baseEdge 4 4 5)).cons
    (baseEdge 5 5 2)).cons (baseEdge 2 2 3)

/-- Left 2-step diamond geodesic `0 → 1 → 6` in `baseField`. -/
def diamondPathLeft :
    Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (6 : Fin 7)) :=
  (Quiver.Path.nil.cons (baseEdge 0 0 1)).cons (baseEdge 6 1 6)

/-- Right 2-step diamond geodesic `0 → 4 → 6` in `baseField`. -/
def diamondPathRight :
    Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (6 : Fin 7)) :=
  (Quiver.Path.nil.cons (baseEdge 3 0 4)).cons (baseEdge 7 4 6)

/-- 1-step route `0 → 4` in `baseField`. -/
def homeToDetour1Path :
    Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (4 : Fin 7)) :=
  Quiver.Path.nil.cons (baseEdge 3 0 4)

/-- 3-step route `4 → 5 → 2 → 3` in `baseField`. -/
def detour1ToSchoolPath :
    Quiver.Path (RouteGraph.equiv.symm (4 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (3 : Fin 7)) :=
  ((Quiver.Path.nil.cons (baseEdge 4 4 5)).cons (baseEdge 5 5 2)).cons (baseEdge 2 2 3)

/-- 2-step shortcut route `0 → 2 → 3` available in `extendedBaseField`. -/
def expressPath :
    Quiver.Path
      (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep extendedBaseField)
      (RouteGraph.equiv.symm (3 : Fin 7)) :=
  (Quiver.Path.nil.cons (extEdge 8 0 2)).cons (extEdge 2 2 3)

@[simp] theorem length_optimalPath : optimalPath.length = 3 := by rfl
@[simp] theorem length_detourPath : detourPath.length = 4 := by rfl
@[simp] theorem length_diamondPathLeft : diamondPathLeft.length = 2 := by rfl
@[simp] theorem length_diamondPathRight : diamondPathRight.length = 2 := by rfl
@[simp] theorem length_homeToDetour1Path : homeToDetour1Path.length = 1 := by rfl
@[simp] theorem length_detour1ToSchoolPath : detour1ToSchoolPath.length = 3 := by rfl
@[simp] theorem length_expressPath : expressPath.length = 2 := by rfl

private theorem step_to_0 {t a} (h : schoolStep t a 0) : False := by simp [schoolStep_def] at h
private theorem step_to_1 {t a} (h : schoolStep t a 1) : t = 0 ∧ a = 0 := by
  simpa [schoolStep_def] using h
private theorem step_to_4 {t a} (h : schoolStep t a 4) : t = 3 ∧ a = 0 := by
  simpa [schoolStep_def] using h
private theorem step_to_5 {t a} (h : schoolStep t a 5) : t = 4 ∧ a = 4 := by
  simpa [schoolStep_def] using h
private theorem step_to_3 {t a} (h : schoolStep t a 3) : t = 2 ∧ a = 2 := by
  simpa [schoolStep_def] using h
private theorem step_to_2 {t a} (h : schoolStep t a 2) :
    (t = 1 ∧ a = 1) ∨ (t = 5 ∧ a = 5) ∨ (t = 8 ∧ a = 0) := by simpa [schoolStep_def] using h
private theorem step_to_6 {t a} (h : schoolStep t a 6) :
    (t = 6 ∧ a = 1) ∨ (t = 7 ∧ a = 4) := by simpa [schoolStep_def] using h

private theorem path_0_0_eq_nil {B : Set (Fin 9)}
    (γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep B)
      (RouteGraph.equiv.symm (0 : Fin 7))) : γ = Quiver.Path.nil := by
  cases γ with | nil => rfl | cons _ e => exact False.elim (step_to_0 e.2.2)

private theorem no_path_4_0 {B : Set (Fin 9)}
    (γ : Quiver.Path (RouteGraph.equiv.symm (4 : Fin 7) : RouteGraph (Fin 7) schoolStep B)
      (RouteGraph.equiv.symm (0 : Fin 7))) : False := by
  cases γ with | cons _ e => exact step_to_0 e.2.2

private theorem path_0_1_eq
    (γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (1 : Fin 7))) : γ = Quiver.Path.nil.cons (baseEdge 0 0 1) := by
  cases γ with
  | cons γ₁ e₁ =>
    obtain ⟨ht, hx⟩ := step_to_1 e₁.2.2
    obtain rfl := eq_of_equiv_eq hx; obtain rfl := path_0_0_eq_nil γ₁
    exact congrArg Quiver.Path.nil.cons (Subtype.ext ht)

private theorem path_0_4_eq
    (γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (4 : Fin 7))) : γ = homeToDetour1Path := by
  cases γ with
  | cons γ₁ e₁ =>
    obtain ⟨ht, hx⟩ := step_to_4 e₁.2.2
    obtain rfl := eq_of_equiv_eq hx; obtain rfl := path_0_0_eq_nil γ₁
    exact congrArg Quiver.Path.nil.cons (Subtype.ext ht)

private theorem path_0_5_eq
    (γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (5 : Fin 7))) :
    γ = homeToDetour1Path.cons (baseEdge 4 4 5) := by
  cases γ with
  | cons γ₁ e₁ =>
    obtain ⟨ht, hx⟩ := step_to_5 e₁.2.2
    obtain rfl := eq_of_equiv_eq hx; obtain rfl := path_0_4_eq γ₁
    exact congrArg homeToDetour1Path.cons (Subtype.ext ht)

/-- Complete classification of walks from `0` to `3` in `baseField`: `optimalPath` (length `3`)
and `detourPath` (length `4`). -/
theorem path_0_3_eq
    (γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (3 : Fin 7))) : γ = optimalPath ∨ γ = detourPath := by
  cases γ with
  | cons γ₁ e₁ =>
    obtain ⟨ht₁, hx₁⟩ := step_to_3 e₁.2.2; obtain rfl := eq_of_equiv_eq hx₁
    have he₁ : e₁ = baseEdge 2 2 3 := Subtype.ext ht₁
    cases γ₁ with
    | cons γ₂ e₂ =>
      rcases step_to_2 e₂.2.2 with ⟨ht₂, hx₂⟩ | ⟨ht₂, hx₂⟩ | ⟨ht₂, _⟩
      · left; obtain rfl := eq_of_equiv_eq hx₂; obtain rfl := path_0_1_eq γ₂
        have he₂ : e₂ = baseEdge 1 1 2 := Subtype.ext ht₂
        rw [he₁, he₂]; rfl
      · right; obtain rfl := eq_of_equiv_eq hx₂; obtain rfl := path_0_5_eq γ₂
        have he₂ : e₂ = baseEdge 5 5 2 := Subtype.ext ht₂
        rw [he₁, he₂]; rfl
      · exact False.elim (e₂.2.1 ht₂)

theorem routeDist_0_3 : routeDist schoolStep baseField 0 3 = 3 := by
  refine le_antisymm (by simpa using routeDist_le_length optimalPath) ?_
  rw [le_routeDist_iff]; intro γ
  rcases path_0_3_eq γ with rfl | rfl
  · simp
  · rw [length_detourPath]; decide

theorem isGeodesic_optimalPath : IsGeodesic schoolStep baseField optimalPath := by
  rw [isGeodesic_def, routeDist_0_3, length_optimalPath]; rfl

theorem not_isGeodesic_detourPath : ¬ IsGeodesic schoolStep baseField detourPath := by
  rw [isGeodesic_def, routeDist_0_3, length_detourPath]; decide

theorem eq_optimalPath_of_isGeodesic
    {γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (3 : Fin 7))}
    (hγ : IsGeodesic schoolStep baseField γ) : γ = optimalPath := by
  rcases path_0_3_eq γ with rfl | rfl
  · rfl
  · exact False.elim (not_isGeodesic_detourPath hγ)

theorem routeDist_3_0_eq_top : routeDist schoolStep baseField 3 0 = ⊤ := by
  rw [routeDist_eq_top_iff_isEmpty]
  exact ⟨fun γ ↦ by cases γ with | cons _ e => exact step_to_0 e.2.2⟩

/-- Directed route distance is genuinely asymmetric (`d(0, 3) ≠ d(3, 0)`). -/
theorem routeDist_0_3_ne_symm :
    routeDist schoolStep baseField 0 3 ≠ routeDist schoolStep baseField 3 0 := by
  rw [routeDist_0_3, routeDist_3_0_eq_top]; decide

theorem office_isEssential : IsEssentialWaypoint schoolStep baseField 0 3 1 := by
  intro γ hγ; rw [eq_optimalPath_of_isGeodesic hγ]; simp [optimalPath]

theorem gate_isEssential : IsEssentialWaypoint schoolStep baseField 0 3 2 := by
  intro γ hγ; rw [eq_optimalPath_of_isGeodesic hγ]; simp [optimalPath]

theorem office_isPerfect : IsPerfectWaypoint schoolStep baseField 0 3 1 :=
  office_isEssential.isPerfect (by rw [routeDist_0_3]; decide)

theorem gate_isPerfect : IsPerfectWaypoint schoolStep baseField 0 3 2 :=
  gate_isEssential.isPerfect (by rw [routeDist_0_3]; decide)

theorem anchorExcess_office : anchorExcess schoolStep baseField 0 3 1 = 0 :=
  anchorExcess_eq_zero_of_mem_routeInterval (by rw [routeDist_0_3]; decide) office_isPerfect

theorem anchorExcess_gate : anchorExcess schoolStep baseField 0 3 2 = 0 :=
  anchorExcess_eq_zero_of_mem_routeInterval (by rw [routeDist_0_3]; decide) gate_isPerfect

theorem routeDist_0_4 : routeDist schoolStep baseField 0 4 = 1 := by
  refine le_antisymm (by simpa using routeDist_le_length homeToDetour1Path) ?_
  rw [le_routeDist_iff]; intro γ; rw [path_0_4_eq γ]; simp

theorem routeDist_4_3 : routeDist schoolStep baseField 4 3 = 3 := by
  refine le_antisymm (by simpa using routeDist_le_length detour1ToSchoolPath) ?_
  rw [le_routeDist_iff]; intro γ
  cases γ with
  | cons γ₁ e₁ =>
    obtain ⟨_, hx₁⟩ := step_to_3 e₁.2.2; obtain rfl := eq_of_equiv_eq hx₁
    cases γ₁ with
    | cons γ₂ e₂ =>
      rcases step_to_2 e₂.2.2 with ⟨_, hx₂⟩ | ⟨_, hx₂⟩ | ⟨ht₂, _⟩
      · obtain rfl := eq_of_equiv_eq hx₂
        cases γ₂ with
        | cons γ₃ e₃ =>
          obtain ⟨_, hx₃⟩ := step_to_1 e₃.2.2; obtain rfl := eq_of_equiv_eq hx₃
          exact False.elim (no_path_4_0 γ₃)
      · obtain rfl := eq_of_equiv_eq hx₂
        cases γ₂ with
        | cons γ₃ _ =>
          exact WithTop.coe_le_coe.2 (by simp [Quiver.Path.length_cons])
      · exact False.elim (e₂.2.1 ht₂)

/-- Detouring through waypoint `4` incurs strictly positive anchor excess (`1`). -/
theorem anchorExcess_detour1 : anchorExcess schoolStep baseField 0 3 4 = 1 := by
  rw [anchorExcess_def, routeDist_0_4, routeDist_4_3, routeDist_0_3]; rfl

theorem anchorExcess_detour1_pos : 0 < anchorExcess schoolStep baseField 0 3 4 := by
  rw [anchorExcess_detour1]; decide

theorem detour1_not_mem_routeInterval : (4 : Fin 7) ∉ routeInterval schoolStep baseField 0 3 := by
  rw [mem_routeInterval_iff, routeDist_0_3, routeDist_0_4, routeDist_4_3]; decide

/-- Complete classification of walks in the diamond from `0` to `6` in `baseField`: two distinct
geodesics of length `2`. -/
theorem path_0_6_eq
    (γ : Quiver.Path (RouteGraph.equiv.symm (0 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (6 : Fin 7))) : γ = diamondPathLeft ∨ γ = diamondPathRight := by
  cases γ with
  | cons γ₁ e₁ =>
    rcases step_to_6 e₁.2.2 with ⟨ht₁, hx₁⟩ | ⟨ht₁, hx₁⟩
    · left; obtain rfl := eq_of_equiv_eq hx₁; obtain rfl := path_0_1_eq γ₁
      have he₁ : e₁ = baseEdge 6 1 6 := Subtype.ext ht₁
      rw [he₁]; rfl
    · right; obtain rfl := eq_of_equiv_eq hx₁; obtain rfl := path_0_4_eq γ₁
      have he₁ : e₁ = baseEdge 7 4 6 := Subtype.ext ht₁
      rw [he₁]; rfl

theorem routeDist_0_6 : routeDist schoolStep baseField 0 6 = 2 := by
  refine le_antisymm (by simpa using routeDist_le_length diamondPathLeft) ?_
  rw [le_routeDist_iff]; intro γ
  rcases path_0_6_eq γ with rfl | rfl <;> simp

theorem isGeodesic_diamondPathLeft : IsGeodesic schoolStep baseField diamondPathLeft := by
  rw [isGeodesic_def, routeDist_0_6, length_diamondPathLeft]; rfl

theorem isGeodesic_diamondPathRight : IsGeodesic schoolStep baseField diamondPathRight := by
  rw [isGeodesic_def, routeDist_0_6, length_diamondPathRight]; rfl

/-- Sharpness witness for the waypoint hierarchy: in the diamond from `0` to `6`, waypoint `1`
is perfect yet not essential. -/
theorem office_isPerfect_diamond : IsPerfectWaypoint schoolStep baseField 0 6 1 := by
  have hfin : routeDist schoolStep baseField 0 6 < ⊤ := by rw [routeDist_0_6]; decide
  refine (mem_routeInterval_iff_exists_geodesic hfin).2
    ⟨diamondPathLeft, isGeodesic_diamondPathLeft, ?_⟩
  simp [diamondPathLeft]

theorem office_not_isEssential_diamond : ¬ IsEssentialWaypoint schoolStep baseField 0 6 1 := by
  intro hess
  have hmem := hess diamondPathRight isGeodesic_diamondPathRight
  rw [diamondPathRight, Quiver.Path.vertices_cons, Quiver.Path.vertices_cons,
    Quiver.Path.vertices_nil] at hmem
  simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (h | h) | h <;> exact absurd (RouteGraph.equiv.symm.injective h) (by decide)

/-- Sharpness witness for base-field extension: adjoining trail `8` strictly lowers route
distance from `0` to `3` from `3` to `2`. -/
theorem routeDist_extended_0_3 : routeDist schoolStep extendedBaseField 0 3 = 2 := by
  refine le_antisymm (by simpa using routeDist_le_length expressPath) ?_
  rw [le_routeDist_iff]; intro γ
  cases γ with
  | cons γ₁ e₁ =>
    obtain ⟨_, hx₁⟩ := step_to_3 e₁.2.2
    obtain rfl := eq_of_equiv_eq hx₁
    have hne : γ₁.length ≠ 0 := fun h0 ↦ by
      have heq : (0 : Fin 7) = 2 :=
        RouteGraph.equiv.symm.injective (eq_of_path_length_eq_zero γ₁ h0)
      exact absurd heq (by decide)
    exact WithTop.coe_le_coe.2 (by omega : 2 ≤ γ₁.length + 1)

theorem routeDist_extended_lt_base :
    routeDist schoolStep extendedBaseField 0 3 < routeDist schoolStep baseField 0 3 := by
  rw [routeDist_extended_0_3, routeDist_0_3]; decide

/-- The familiar anchor set `{1, 2}` (Office and Gate). -/
def familiarAnchors : Set (Fin 7) := { 1, 2 }

theorem familiarAnchors_def : familiarAnchors = { 1, 2 } := by rfl

theorem school_not_mem_familiarAnchors : (3 : Fin 7) ∉ familiarAnchors := by
  simp [familiarAnchors_def]

theorem school_mem_anchorClosure :
    (3 : Fin 7) ∈ anchorClosure schoolStep baseField familiarAnchors :=
  ⟨2, by simp [familiarAnchors_def], ⟨Quiver.Path.nil.cons (baseEdge 2 2 3)⟩⟩

/-- Strict expansion of `anchorClosure`: `3 ∉ {1, 2}` while `3 ∈ anchorClosure {1, 2}`. -/
theorem familiarAnchors_ssubset_anchorClosure :
    familiarAnchors ⊂ anchorClosure schoolStep baseField familiarAnchors :=
  ⟨subset_anchorClosure schoolStep baseField familiarAnchors, fun hsub ↦
    school_not_mem_familiarAnchors (hsub school_mem_anchorClosure)⟩

/-- Anchor distance from `{1, 2}` to `3` is `1`, strictly smaller than `routeDist 0 3 = 3`. -/
theorem anchorDist_familiarAnchors_school :
    anchorDist schoolStep baseField familiarAnchors 3 = 1 := by
  have hgate : (2 : Fin 7) ∈ familiarAnchors := by simp [familiarAnchors_def]
  let p : Quiver.Path
      (RouteGraph.equiv.symm (2 : Fin 7) : RouteGraph (Fin 7) schoolStep baseField)
      (RouteGraph.equiv.symm (3 : Fin 7)) :=
    Quiver.Path.nil.cons (baseEdge 2 2 3)
  refine le_antisymm ?_ ?_
  · exact (anchorDist_le hgate 3).trans (by simpa [p] using routeDist_le_length p)
  · rw [le_anchorDist_iff]; intro s hs; rw [le_routeDist_iff]; intro γ
    have hne : γ.length ≠ 0 := fun h0 ↦
      school_not_mem_familiarAnchors
        ((RouteGraph.equiv.symm.injective (eq_of_path_length_eq_zero γ h0)) ▸ hs)
    exact WithTop.coe_le_coe.2 (Nat.one_le_iff_ne_zero.2 hne)

end SchoolExample

end Papers.arxiv_2504_04313
