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

public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Data.Set.Basic

/-!
# Route Units, Pedagogical Base Fields, Route Graphs, and Teaching Atlases

This module formalizes the foundational objects and elementary results from Sections 1--3 of
Ivan Z. Feng, *The Math Teaching Atlas: Trails, Anchors, and Compass in Action*
(`arXiv:2504.04313v3`):

1. **Waypoints, route units, and pedagogical base fields**:
   directed route units `RouteUnit` (`A \xRightarrow{P} B`) with optional trail justifications,
   defective route units (`RouteUnit.isDefective`), two-way route units (`TwoWayRouteUnit`),
   pedagogical base fields `B : Set T`, and `B`-irreducible route units (`IsIrreducible`).
2. **Instantiation and base-field extension**:
   specialization of parameterized route units (`instantiation`) and monotonicity of
   `B`-irreducibility under enlarging the pedagogical base field (`IsIrreducible.mono`).
3. **Routeways and the route graph**:
   finite chains of route units (`Routeway`, realized via `Quiver.Path` on `UniversalRouteQuiver`),
   `B`-irreducible routeways (`IsIrreducibleRouteway`), monotonicity under base-field extension
   (`IsIrreducibleRouteway.mono`), the route graph `RouteGraph` equipped with its canonical
   Mathlib `Quiver` structure, the inclusion prefunctor `RouteGraph.inclusionPrefunctor` for
   `B ⊆ B'`, and the equivalence between `B`-irreducible routeways and directed walks in
   `RouteGraph`.
4. **Roadmaps, teaching atlases, and driving simulations**:
   roadmaps (`Roadmap`) and their induced subgraph (`Roadmap.toWideSubquiver`, `Roadmap.waypoints`),
   teaching atlases (`TeachingAtlas`), parameterized routeways (`ParameterizedRouteway`),
   driving simulations (`IsDrivingSimulation`), preservation of validity under specialization
   (`simulation_preserves`), and concrete counterexample detection (`counterexample_detector`).

## Main declarations

- `RouteUnit`, `RouteUnit.isDefective`, `TwoWayRouteUnit`
- `IsIrreducible`, `instantiation`, `IsIrreducible.mono`
- `UniversalRouteQuiver`, `Routeway`, `IsIrreducibleRouteway`, `IsIrreducibleRouteway.mono`
- `RouteGraph`, `RouteGraph.instQuiver`, `RouteGraph.inclusionPrefunctor`,
  `RouteGraph.pathEquivIrreducibleRouteway`
- `Roadmap`, `Roadmap.toWideSubquiver`, `Roadmap.waypoints`, `TeachingAtlas`
- `ParameterizedRouteway`, `IsDrivingSimulation`, `simulation_preserves`,
  `counterexample_detector`

## Source correspondence

- `main.tex` (`arXiv:2504.04313v3`):
  - Section 1.1: `RouteUnit`, `RouteUnit.isDefective`,
    `TwoWayRouteUnit`, `IsIrreducible`.
  - `\label{def:basefield}`: pedagogical base field `B : Set T`.
  - `\label{def:B-irreducible}`: `IsIrreducible`.
  - `\label{lem:instantiation}`: `instantiation`.
  - `\label{lem:B-extension-irreducible}`: `IsIrreducible.mono`.
  - Section 1.2: `Routeway`,
    `IsIrreducibleRouteway`.
  - `\label{cor:B-extension-routeway}`: `IsIrreducibleRouteway.mono`.
  - `\label{def:routegraph}`: `RouteGraph`, `RouteGraph.instQuiver`,
    `RouteGraph.inclusionPrefunctor`, `RouteGraph.pathEquivIrreducibleRouteway`.
  - Section 2: `Roadmap`,
    `Roadmap.toWideSubquiver`, `Roadmap.waypoints`, `TeachingAtlas`.
  - Section 3.2: `ParameterizedRouteway`, `IsDrivingSimulation`,
    `simulation_preserves`, `counterexample_detector`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_04313

universe u v w

/-! ### Waypoints, Route Units, and Pedagogical Base Fields -/

/-- A directed route unit `A \xRightarrow{P} B` from initial waypoint `init` to terminal waypoint
`term`, carrying an optional trail justification `trail : Option T`. When `trail = none`, the
route unit is defective. -/
@[ext]
structure RouteUnit (W : Type u) (T : Type v) : Type max u v where
  /-- Initial waypoint (premise). -/
  init : W
  /-- Terminal waypoint (conclusion). -/
  term : W
  /-- Optional explicit trail justifying the step from `init` to `term`. -/
  trail : Option T

namespace RouteUnit

variable {W : Type u} {T : Type v}

/-- A route unit is defective when its trail justification is omitted. -/
def isDefective (u : RouteUnit W T) : Prop :=
  u.trail.isNone

theorem isDefective_def (u : RouteUnit W T) : u.isDefective ↔ u.trail.isNone :=
  Iff.rfl

@[simp]
theorem isDefective_iff (u : RouteUnit W T) : u.isDefective ↔ u.trail = none := by
  cases u with
  | mk init term trail => cases trail <;> simp [isDefective]

theorem not_isDefective_some (a b : W) (p : T) : ¬ (RouteUnit.mk a b (some p)).isDefective := by
  simp

theorem isDefective_none (a b : W) : (⟨a, b, none⟩ : RouteUnit W T).isDefective :=
  rfl

end RouteUnit

/-- A two-way route unit `A \xLeftrightarrow{P} B` where the trail `trail` explicitly justifies
both directions `left \Rightarrow right` and `right \Rightarrow left`. -/
@[ext]
structure TwoWayRouteUnit (W : Type u) (T : Type v) : Type max u v where
  /-- Left waypoint. -/
  left : W
  /-- Right waypoint. -/
  right : W
  /-- Trail justifying both directions between `left` and `right`. -/
  trail : T

namespace TwoWayRouteUnit

variable {W : Type u} {T : Type v}

/-- The forward directed route unit `left \xRightarrow{trail} right`. -/
def forward (u : TwoWayRouteUnit W T) : RouteUnit W T :=
  ⟨u.left, u.right, some u.trail⟩

/-- The backward directed route unit `right \xRightarrow{trail} left`. -/
def backward (u : TwoWayRouteUnit W T) : RouteUnit W T :=
  ⟨u.right, u.left, some u.trail⟩

@[simp]
theorem forward_init (u : TwoWayRouteUnit W T) : u.forward.init = u.left := rfl

@[simp]
theorem forward_term (u : TwoWayRouteUnit W T) : u.forward.term = u.right := rfl

@[simp]
theorem forward_trail (u : TwoWayRouteUnit W T) : u.forward.trail = some u.trail := rfl

@[simp]
theorem backward_init (u : TwoWayRouteUnit W T) : u.backward.init = u.right := rfl

@[simp]
theorem backward_term (u : TwoWayRouteUnit W T) : u.backward.term = u.left := rfl

@[simp]
theorem backward_trail (u : TwoWayRouteUnit W T) : u.backward.trail = some u.trail := rfl

end TwoWayRouteUnit

/-! ### `B`-Irreducibility, Instantiation, and Base-Field Extension -/

section Irreducibility

variable {W : Type u} {T : Type v}

/-- Given a single-application relation `singleStep p a b` (meaning `b` follows from `a` by one
application of trail `p` via parameter specialization/renaming) and a pedagogical base field
`B : Set T`, a route unit `u` is `B`-irreducible if it carries a trail `p ∈ B` satisfying
`singleStep p u.init u.term`. -/
def IsIrreducible (singleStep : T → W → W → Prop) (B : Set T) (u : RouteUnit W T) : Prop :=
  ∃ p : T, u.trail = some p ∧ p ∈ B ∧ singleStep p u.init u.term

theorem isIrreducible_def (singleStep : T → W → W → Prop) (B : Set T) (u : RouteUnit W T) :
    IsIrreducible singleStep B u ↔ ∃ p : T, u.trail = some p ∧ p ∈ B ∧ singleStep p u.init u.term :=
  Iff.rfl

@[simp]
theorem isIrreducible_mk_some (singleStep : T → W → W → Prop) (B : Set T) (a b : W) (p : T) :
    IsIrreducible singleStep B ⟨a, b, some p⟩ ↔ p ∈ B ∧ singleStep p a b := by
  simp [IsIrreducible]

@[simp]
theorem not_isIrreducible_mk_none (singleStep : T → W → W → Prop) (B : Set T) (a b : W) :
    ¬ IsIrreducible singleStep B ⟨a, b, none⟩ := by
  simp [IsIrreducible]

theorem IsIrreducible.not_isDefective {singleStep : T → W → W → Prop} {B : Set T}
    {u : RouteUnit W T} (hu : IsIrreducible singleStep B u) : ¬ u.isDefective := by
  rcases hu with ⟨p, hp, _, _⟩
  simp [hp]

/-- **Instantiation lemma**: if a parameterized route unit
`A(u) \xRightarrow{P(u)} B(u)` is sound whenever `H(u)` holds, and `H(a)` holds for a concrete
specialization `a`, then `A(a) \xRightarrow{P(a)} B(a)` is sound. -/
theorem instantiation {ι : Type w} (A B : ι → W) (P : ι → T) (H : ι → Prop)
    (sound : RouteUnit W T → Prop)
    (hgen : ∀ u : ι, H u → sound ⟨A u, B u, some (P u)⟩)
    {a : ι} (ha : H a) :
    sound ⟨A a, B a, some (P a)⟩ :=
  hgen a ha

/-- **Monotonicity under base-field extension**: if
`B ⊆ B'` and a route unit is `B`-irreducible, then it is also `B'`-irreducible. -/
theorem IsIrreducible.mono {singleStep : T → W → W → Prop} {B B' : Set T} (hBB' : B ⊆ B')
    {u : RouteUnit W T} (hu : IsIrreducible singleStep B u) :
    IsIrreducible singleStep B' u := by
  rcases hu with ⟨p, htrail, hpB, hstep⟩
  exact ⟨p, htrail, hBB' hpB, hstep⟩

end Irreducibility

/-! ### Routeways and the Route Graph `Γ_B` -/

/-- Type synonym for `W` carrying the universal quiver whose arrows from `a` to `b` are all
possible optional trail labels `Option T`, so that paths represent arbitrary finite routeways. -/
def UniversalRouteQuiver (W : Type u) (_T : Type v) : Type u :=
  W

namespace UniversalRouteQuiver

variable {W : Type u} {T : Type v}

/-- Equivalence between `UniversalRouteQuiver W T` and `W`. -/
def equiv : UniversalRouteQuiver W T ≃ W :=
  Equiv.refl W

instance instQuiver : Quiver.{v} (UniversalRouteQuiver W T) where
  Hom _ _ := Option T

/-- View an arrow in `UniversalRouteQuiver W T` as a `RouteUnit W T`. -/
def toRouteUnit {a b : UniversalRouteQuiver W T} (e : a ⟶ b) : RouteUnit W T :=
  ⟨equiv a, equiv b, e⟩

@[simp]
theorem toRouteUnit_init {a b : UniversalRouteQuiver W T} (e : a ⟶ b) :
    (toRouteUnit e).init = equiv a := rfl

@[simp]
theorem toRouteUnit_term {a b : UniversalRouteQuiver W T} (e : a ⟶ b) :
    (toRouteUnit e).term = equiv b := rfl

@[simp]
theorem toRouteUnit_trail {a b : UniversalRouteQuiver W T} (e : a ⟶ b) :
    (toRouteUnit e).trail = e := rfl

end UniversalRouteQuiver

/-- A finite routeway from waypoint `a` to waypoint `b`, defined as a
directed path in `UniversalRouteQuiver W T`. The empty routeway `Quiver.Path.nil` has length `0`. -/
abbrev Routeway (W : Type u) (T : Type v) (a b : UniversalRouteQuiver W T) : Type max u v :=
  Quiver.Path a b

section RoutewayIrreducibility

variable {W : Type u} {T : Type v}

/-- A routeway is `B`-irreducible if every individual route unit in the
routeway is `B`-irreducible. -/
inductive IsIrreducibleRouteway (singleStep : T → W → W → Prop) (B : Set T) :
    ∀ {a b : UniversalRouteQuiver W T}, Routeway W T a b → Prop
  | nil {a : UniversalRouteQuiver W T} :
      IsIrreducibleRouteway singleStep B (.nil : Routeway W T a a)
  | cons {a b c : UniversalRouteQuiver W T} {γ : Routeway W T a b} {e : b ⟶ c} :
      IsIrreducibleRouteway singleStep B γ →
      IsIrreducible singleStep B (UniversalRouteQuiver.toRouteUnit e) →
      IsIrreducibleRouteway singleStep B (γ.cons e)

@[simp]
theorem isIrreducibleRouteway_nil (singleStep : T → W → W → Prop) (B : Set T)
    (a : UniversalRouteQuiver W T) :
    IsIrreducibleRouteway singleStep B (.nil : Routeway W T a a) :=
  .nil

@[simp]
theorem isIrreducibleRouteway_cons (singleStep : T → W → W → Prop) (B : Set T)
    {a b c : UniversalRouteQuiver W T} (γ : Routeway W T a b) (e : b ⟶ c) :
    IsIrreducibleRouteway singleStep B (γ.cons e) ↔
      IsIrreducibleRouteway singleStep B γ ∧
        IsIrreducible singleStep B (UniversalRouteQuiver.toRouteUnit e) := by
  constructor
  · intro h
    cases h with
    | cons hγ he => exact ⟨hγ, he⟩
  · rintro ⟨hγ, he⟩
    exact .cons hγ he

@[simp]
theorem isIrreducibleRouteway_toPath (singleStep : T → W → W → Prop) (B : Set T)
    {a b : UniversalRouteQuiver W T} (e : a ⟶ b) :
    IsIrreducibleRouteway singleStep B e.toPath ↔
      IsIrreducible singleStep B (UniversalRouteQuiver.toRouteUnit e) := by
  simp [Quiver.Hom.toPath]

/-- **Base-field extension preserves routeway irreducibility**:
if `B ⊆ B'`, then every `B`-irreducible routeway is also `B'`-irreducible. -/
theorem IsIrreducibleRouteway.mono {singleStep : T → W → W → Prop} {B B' : Set T} (hBB' : B ⊆ B')
    {a b : UniversalRouteQuiver W T} {γ : Routeway W T a b}
    (hγ : IsIrreducibleRouteway singleStep B γ) :
    IsIrreducibleRouteway singleStep B' γ := by
  induction hγ with
  | nil => exact .nil
  | cons _ he ih => exact .cons ih (he.mono hBB')

end RoutewayIrreducibility

/-- The **route graph** `Γ_B` associated with a pedagogical base field
`B : Set T` and single-step relation `singleStep`: its vertices are waypoints `W`, and its directed
edges from `a` to `b` are the `B`-irreducible route units `a \xRightarrow{p} b` (`p ∈ B`).
Distinct trails between the same endpoints yield distinct arrows. -/
def RouteGraph (W : Type u) {T : Type v} (_singleStep : T → W → W → Prop) (_B : Set T) : Type u :=
  W

namespace RouteGraph

variable {W : Type u} {T : Type v} {singleStep : T → W → W → Prop} {B B' : Set T}

/-- Canonical equivalence between vertices of `RouteGraph W singleStep B` and waypoints `W`. -/
def equiv : RouteGraph W singleStep B ≃ W :=
  Equiv.refl W

instance instQuiver : Quiver.{v} (RouteGraph W singleStep B) where
  Hom a b := { p : T // p ∈ B ∧ singleStep p (equiv a) (equiv b) }

/-- Construct an arrow in `RouteGraph` from a `B`-irreducible step. -/
def homOfStep {a b : RouteGraph W singleStep B} (p : T) (hp : p ∈ B)
    (hstep : singleStep p (equiv a) (equiv b)) : a ⟶ b :=
  ⟨p, hp, hstep⟩

/-- The forward arrow contributed to `Γ_B` by a two-way route unit. -/
def homOfTwoWayForward (u : TwoWayRouteUnit W T) (hp : u.trail ∈ B)
    (hstep : singleStep u.trail u.left u.right) :
    (equiv.symm u.left : RouteGraph W singleStep B) ⟶ equiv.symm u.right :=
  ⟨u.trail, hp, hstep⟩

/-- The backward arrow contributed to `Γ_B` by a two-way route unit. -/
def homOfTwoWayBackward (u : TwoWayRouteUnit W T) (hp : u.trail ∈ B)
    (hstep : singleStep u.trail u.right u.left) :
    (equiv.symm u.right : RouteGraph W singleStep B) ⟶ equiv.symm u.left :=
  ⟨u.trail, hp, hstep⟩

/-- When `B ⊆ B'`, the inclusion prefunctor embedding `Γ_B` into `Γ_{B'}`. -/
def inclusionPrefunctor (hBB' : B ⊆ B') :
    RouteGraph W singleStep B ⥤q RouteGraph W singleStep B' where
  obj a := equiv.symm (equiv a)
  map e := ⟨e.1, hBB' e.2.1, e.2.2⟩

@[simp]
theorem inclusionPrefunctor_obj (hBB' : B ⊆ B') (a : RouteGraph W singleStep B) :
    (inclusionPrefunctor hBB').obj a = equiv.symm (equiv a) := rfl

@[simp]
theorem inclusionPrefunctor_map_val (hBB' : B ⊆ B') {a b : RouteGraph W singleStep B} (e : a ⟶ b) :
    ((inclusionPrefunctor hBB').map e).1 = e.1 := rfl

@[simp]
theorem length_mapPath_inclusionPrefunctor (hBB' : B ⊆ B')
    {a b : RouteGraph W singleStep B} (γ : Quiver.Path a b) :
    ((inclusionPrefunctor hBB').mapPath γ).length = γ.length := by
  induction γ with
  | nil => rfl
  | cons γ' e ih =>
    rw [Prefunctor.mapPath_cons, Quiver.Path.length_cons, Quiver.Path.length_cons, ih]

/-- Transport a vertex of `RouteGraph W singleStep B` to `UniversalRouteQuiver W T`. -/
def toUniversal (singleStep : T → W → W → Prop) (B : Set T)
    (a : RouteGraph W singleStep B) : UniversalRouteQuiver W T :=
  a

/-- Transport a vertex of `UniversalRouteQuiver W T` to `RouteGraph W singleStep B`. -/
def ofUniversal (singleStep : T → W → W → Prop) (B : Set T)
    (a : UniversalRouteQuiver W T) : RouteGraph W singleStep B :=
  a

@[simp]
theorem ofUniversal_toUniversal (singleStep : T → W → W → Prop) (B : Set T)
    (a : RouteGraph W singleStep B) :
    ofUniversal singleStep B (toUniversal singleStep B a) = a := rfl

@[simp]
theorem toUniversal_ofUniversal (singleStep : T → W → W → Prop) (B : Set T)
    (a : UniversalRouteQuiver W T) :
    toUniversal singleStep B (ofUniversal singleStep B a) = a := rfl

/-- Embed a walk in `Γ_B` as a general `Routeway`. -/
def toRouteway {a b : RouteGraph W singleStep B} :
    Quiver.Path a b → Routeway W T (toUniversal singleStep B a) (toUniversal singleStep B b)
  | .nil => .nil
  | .cons γ e => (toRouteway γ).cons (some e.1)

@[simp]
theorem length_toRouteway {a b : RouteGraph W singleStep B} (γ : Quiver.Path a b) :
    (toRouteway γ).length = γ.length := by
  induction γ with
  | nil => rfl
  | cons γ' e ih => simp [toRouteway, ih]

theorem isIrreducibleRouteway_toRouteway {a b : RouteGraph W singleStep B} (γ : Quiver.Path a b) :
    IsIrreducibleRouteway singleStep B (toRouteway γ) := by
  induction γ with
  | nil => exact .nil
  | cons γ' e ih =>
    simp only [toRouteway, isIrreducibleRouteway_cons, UniversalRouteQuiver.toRouteUnit,
      isIrreducible_mk_some]
    exact ⟨ih, e.2.1, e.2.2⟩

/-- Recover a walk in `Γ_B` from a `B`-irreducible routeway. -/
def ofIrreducibleRouteway (singleStep : T → W → W → Prop) (B : Set T)
    {a b : UniversalRouteQuiver W T} :
    ∀ (γ : Routeway W T a b), IsIrreducibleRouteway singleStep B γ →
      Quiver.Path (ofUniversal singleStep B a) (ofUniversal singleStep B b)
  | .nil, _ => .nil
  | .cons _ (none : Option T), hγ =>
      False.elim (not_isIrreducible_mk_none singleStep B _ _
        ((isIrreducibleRouteway_cons singleStep B _ none).1 hγ).2)
  | @Quiver.Path.cons _ _ _ x y γ' (some p : Option T), hγ =>
      have hsteps := (isIrreducibleRouteway_cons singleStep B γ' (some p : Option T)).1 hγ
      have hp : p ∈ B ∧ singleStep p
          (equiv (ofUniversal singleStep B x)) (equiv (ofUniversal singleStep B y)) :=
        (isIrreducible_mk_some singleStep B _ _ p).1 hsteps.2
      (ofIrreducibleRouteway singleStep B γ' hsteps.1).cons ⟨p, hp⟩

@[simp]
theorem toRouteway_ofIrreducibleRouteway {a b : UniversalRouteQuiver W T}
    (γ : Routeway W T a b) (hγ : IsIrreducibleRouteway singleStep B γ) :
    toRouteway (ofIrreducibleRouteway singleStep B γ hγ) = γ := by
  induction γ with
  | nil => rfl
  | cons γ' e ih =>
    rcases e with _ | p
    · exact False.elim (not_isIrreducible_mk_none singleStep B _ _
        ((isIrreducibleRouteway_cons singleStep B γ' none).1 hγ).2)
    · simp only [ofIrreducibleRouteway, toRouteway]
      rw [ih]
      rfl

@[simp]
theorem ofIrreducibleRouteway_toRouteway {a b : RouteGraph W singleStep B} (γ : Quiver.Path a b) :
    ofIrreducibleRouteway singleStep B (toRouteway γ) (isIrreducibleRouteway_toRouteway γ) = γ := by
  induction γ with
  | nil => rfl
  | cons γ' e ih =>
    simp only [toRouteway, ofIrreducibleRouteway]
    rw [ih]
    rfl

/-- Canonical equivalence between directed walks in `Γ_B` from `a` to
`b` and `B`-irreducible routeways from `a` to `b`. -/
def pathEquivIrreducibleRouteway (a b : RouteGraph W singleStep B) :
    Quiver.Path a b ≃
      { γ : Routeway W T (toUniversal singleStep B a) (toUniversal singleStep B b) //
        IsIrreducibleRouteway singleStep B γ } where
  toFun γ := ⟨toRouteway γ, isIrreducibleRouteway_toRouteway γ⟩
  invFun γ := ofIrreducibleRouteway singleStep B γ.1 γ.2
  left_inv := ofIrreducibleRouteway_toRouteway
  right_inv γ := Subtype.ext (toRouteway_ofIrreducibleRouteway γ.1 γ.2)

end RouteGraph

/-! ### Roadmaps and Teaching Atlases -/

section RoadmapsAndAtlases

variable {W : Type u} {T : Type v}

/-- A **roadmap** in `Γ_B` is a chosen collection of `B`-irreducible
routeways from a given starting point `start` to a given destination `dest`. -/
structure Roadmap (W : Type u) {T : Type v} (singleStep : T → W → W → Prop) (B : Set T) :
    Type max u v where
  /-- Starting waypoint of the roadmap. -/
  start : RouteGraph W singleStep B
  /-- Destination waypoint of the roadmap. -/
  dest : RouteGraph W singleStep B
  /-- Selected `B`-irreducible routeways from `start` to `dest`. -/
  routes : Set (Quiver.Path start dest)

namespace Roadmap

variable {singleStep : T → W → W → Prop} {B : Set T}

/-- The set of waypoints visited along at least one routeway in the roadmap
(Remark: "Roadmaps as subgraphs"). -/
def waypoints (R : Roadmap W singleStep B) : Set (RouteGraph W singleStep B) :=
  { x | ∃ γ ∈ R.routes, x ∈ γ.vertices }

/-- The wide subquiver of `Γ_B` consisting of all irreducible route units appearing on some
routeway in `R` (Remark: "Roadmaps as subgraphs"). -/
def toWideSubquiver (R : Roadmap W singleStep B) :
    WideSubquiver (RouteGraph W singleStep B) :=
  fun a b ↦ { e | ∃ (γ : Quiver.Path R.start R.dest) (γ₁ : Quiver.Path R.start a)
      (γ₂ : Quiver.Path b R.dest), γ ∈ R.routes ∧ γ = (γ₁.cons e).comp γ₂ }

theorem mem_waypoints_of_mem_routes {R : Roadmap W singleStep B}
    {γ : Quiver.Path R.start R.dest} (hγ : γ ∈ R.routes)
    {x : RouteGraph W singleStep B} (hx : x ∈ γ.vertices) :
    x ∈ R.waypoints :=
  ⟨γ, hγ, hx⟩

theorem mem_waypoints_of_toWideSubquiver_left {R : Roadmap W singleStep B}
    {a b : RouteGraph W singleStep B} {e : a ⟶ b} (he : e ∈ R.toWideSubquiver a b) :
    a ∈ R.waypoints := by
  rcases he with ⟨γ, γ₁, γ₂, hγ, rfl⟩
  refine ⟨(γ₁.cons e).comp γ₂, hγ, ?_⟩
  rw [Quiver.Path.vertices_comp, Quiver.Path.vertices_cons, List.concat_eq_append,
    List.dropLast_concat]
  exact List.mem_append_left _ γ₁.end_mem_vertices

theorem mem_waypoints_of_toWideSubquiver_right {R : Roadmap W singleStep B}
    {a b : RouteGraph W singleStep B} {e : a ⟶ b} (he : e ∈ R.toWideSubquiver a b) :
    b ∈ R.waypoints := by
  rcases he with ⟨γ, γ₁, γ₂, hγ, rfl⟩
  refine ⟨(γ₁.cons e).comp γ₂, hγ, ?_⟩
  rw [Quiver.Path.vertices_comp]
  exact List.mem_append_right _ γ₂.start_mem_vertices

end Roadmap

/-- A **teaching atlas** on a target set of waypoints
`X : Set (RouteGraph W singleStep B)` in `Γ_B` is an indexed family of roadmaps `{R_i}_{i ∈ ι}`
whose combined routeways visit every target waypoint `x ∈ X`. -/
structure TeachingAtlas (W : Type u) {T : Type v} (singleStep : T → W → W → Prop) (B : Set T)
    (X : Set (RouteGraph W singleStep B)) (ι : Type w) : Type max u v w where
  /-- Component roadmaps of the teaching atlas. -/
  roadmaps : ι → Roadmap W singleStep B
  /-- Every target waypoint `x ∈ X` appears as a waypoint on some routeway of some roadmap. -/
  covers : ∀ x ∈ X, ∃ i : ι, x ∈ (roadmaps i).waypoints

end RoadmapsAndAtlases

/-! ### Parameterized Routeways and Driving Simulations -/

section DrivingSimulation

variable {W : Type u} {T : Type v} {ι : Type w}

/-- A **parameterized routeway** indexed by formal parameters `u : ι`,
connecting parameterized endpoints `start u` and `dest u`. -/
structure ParameterizedRouteway (W : Type u) (T : Type v) (ι : Type w) : Type max u v w where
  /-- Parameterized starting waypoint. -/
  start : ι → UniversalRouteQuiver W T
  /-- Parameterized destination waypoint. -/
  dest : ι → UniversalRouteQuiver W T
  /-- Parameterized routeway for each parameter value `u : ι`. -/
  route : ∀ u : ι, Routeway W T (start u) (dest u)

/-- Predicate stating that every route unit in a routeway satisfies `sound`. -/
inductive RoutewayAllSound (sound : RouteUnit W T → Prop) :
    ∀ {a b : UniversalRouteQuiver W T}, Routeway W T a b → Prop
  | nil {a : UniversalRouteQuiver W T} :
      RoutewayAllSound sound (.nil : Routeway W T a a)
  | cons {a b c : UniversalRouteQuiver W T} {γ : Routeway W T a b} {e : b ⟶ c} :
      RoutewayAllSound sound γ →
      sound (UniversalRouteQuiver.toRouteUnit e) →
      RoutewayAllSound sound (γ.cons e)

@[simp]
theorem routewayAllSound_nil (sound : RouteUnit W T → Prop) (a : UniversalRouteQuiver W T) :
    RoutewayAllSound sound (.nil : Routeway W T a a) :=
  .nil

@[simp]
theorem routewayAllSound_cons (sound : RouteUnit W T → Prop)
    {a b c : UniversalRouteQuiver W T} (γ : Routeway W T a b) (e : b ⟶ c) :
    RoutewayAllSound sound (γ.cons e) ↔
      RoutewayAllSound sound γ ∧ sound (UniversalRouteQuiver.toRouteUnit e) := by
  constructor
  · intro h
    cases h with
    | cons hγ he => exact ⟨hγ, he⟩
  · rintro ⟨hγ, he⟩
    exact .cons hγ he

/-- A **driving simulation** is a concrete specialization `a : ι` of a
parameterized routeway `γ` satisfying the hypothesis family `H` and such that all instantiated
route units are sound. -/
def IsDrivingSimulation (γ : ParameterizedRouteway W T ι) (H : ι → Prop)
    (sound : RouteUnit W T → Prop) (a : ι) : Prop :=
  H a ∧ RoutewayAllSound sound (γ.route a)

/-- **Simulation preserves routeways**: if a parameterized
routeway `γ(u)` is sound whenever `H(u)` holds, and `H(a)` holds for a specialization `a`, then
`γ(a)` is sound (hence `a` is a valid driving simulation). -/
theorem simulation_preserves (γ : ParameterizedRouteway W T ι) (H : ι → Prop)
    (sound : RouteUnit W T → Prop)
    (hgen : ∀ u : ι, H u → RoutewayAllSound sound (γ.route u))
    {a : ι} (ha : H a) :
    IsDrivingSimulation γ H sound a :=
  ⟨ha, hgen a ha⟩

/-- **Concrete counterexample detector**: if a
specialization `a` satisfies the hypothesis family `H(a)` yet fails to yield a sound specialized
routeway `γ(a)`, then the proposed universal parameterized routeway is false. -/
theorem counterexample_detector (γ : ParameterizedRouteway W T ι) (H : ι → Prop)
    (sound : RouteUnit W T → Prop)
    {a : ι} (ha : H a) (hfail : ¬ RoutewayAllSound sound (γ.route a)) :
    ¬ ∀ u : ι, H u → RoutewayAllSound sound (γ.route u) :=
  fun hgen ↦ hfail (hgen a ha)

end DrivingSimulation

end Papers.arxiv_2504_04313
