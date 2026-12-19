/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WellFounded

/-! # Games as recursive finite-powerset coalgebras (Theorem 3.14) -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory

universe u v

open Classical in
/-- The covariant finite powerset functor, acting by direct image. -/
noncomputable abbrev finitePowerset := ofTypeFunctor Finset.{u}

/-- The structure map gives the finite set of immediate successors. -/
abbrev successors (C : Endofunctor.Coalgebra finitePowerset.{u}) (x : C.V) : Finset C.V := C.str x

open Classical in
/-- Universal property of a recursive finite-powerset coalgebra. -/
def Recursive (C : Endofunctor.Coalgebra finitePowerset.{u}) : Prop :=
  ∀ (A : Type u) (alg : Finset A → A),
    ∃! f : C.V → A, ∀ x, f x = alg ((successors C x).image f)

/-- The finite options of each vertex present the edge relation without repetitions. -/
structure Game where
  /-- The set of positions need not be finite. -/
  Position : Type u
  /-- All legal one-step successors. -/
  options : Position → Finset Position
  /-- Definition 2.1, finite time: there is no infinite play. -/
  finiteTime : IsEmpty {p : ℕ → Position // ∀ n, p (n + 1) ∈ options (p n)}

/-- The underlying finite-powerset coalgebra. -/
@[expose] def Game.coalgebra (G : Game) : Endofunctor.Coalgebra finitePowerset :=
  ⟨G.Position, ↾G.options⟩

open Classical in
/-- Well-founded finite branching permits evaluation in any universe. -/
theorem unique_foldWith_of_wf {X : Type u} {A : Type v} (opts : X → Finset X)
    (wf : WellFounded (fun y x => y ∈ opts x)) (alg : X → Finset A → A) :
    ∃! f : X → A, ∀ x, f x = alg x ((opts x).image f) := by
  let step (x : X) (rec : ∀ y, y ∈ opts x → A) :=
    alg x ((opts x).attach.image (fun y => rec y.val y.property))
  let fold := wf.fix step
  have eqn (x : X) : fold x = alg x ((opts x).image fold) := by
    unfold fold
    rw [WellFounded.fix_eq]
    dsimp only [step]
    congr 1
    ext a
    simp [Finset.mem_image]
  refine ⟨fold, eqn, ?_⟩
  intro other ho
  funext x
  induction x using wf.induction with
  | h x ih =>
    rw [ho, eqn]
    exact congrArg (alg x) (Finset.image_congr ih)


open Classical in
/-- Ordinary evaluation specializes the dependent algebra to a constant family. -/
theorem unique_fold_of_wf {X : Type u} {A : Type v} (opts : X → Finset X)
    (wf : WellFounded (fun y x => y ∈ opts x)) (alg : Finset A → A) :
    ∃! f : X → A, ∀ x, f x = alg ((opts x).image f) :=
  unique_foldWith_of_wf opts wf (fun _ => alg)

/-- Proposition 3.10. Extract a natural-number height from the max-successor algebra.
Conversely, fold by well-founded recursion on moves. -/
theorem recursive_iff_wellFounded (C : Endofunctor.Coalgebra finitePowerset.{u}) :
    Recursive C ↔ WellFounded (fun y x => y ∈ successors C x) := by
  classical
  constructor
  · intro h
    let _ : DecidableEq (ULift.{u} ℕ) := fun a b => Classical.propDecidable (a = b)
    obtain ⟨rank, hrank, _⟩ := h (ULift.{u} ℕ) (fun s => ⟨s.sup ULift.down + 1⟩)
    apply Subrelation.wf (r := fun y x => (rank y).down < (rank x).down) _
      (measure (fun y => (rank y).down)).wf
    intro y x hy
    have hx := congrArg ULift.down (hrank x)
    dsimp only at hx
    rw [hx]
    apply Nat.lt_succ_of_le
    apply Finset.le_sup (b := rank y)
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · exact fun wf _ a => unique_fold_of_wf _ wf a

/-- Definition 3.12: preserve each move and lift every move out of the image. -/
@[ext]
structure GameHom (G H : Game.{u}) where
  /-- Map on positions. -/
  fn : G.Position → H.Position
  /-- Forward edge condition. -/
  preserve : ∀ x y, y ∈ G.options x → fn y ∈ H.options (fn x)
  /-- Backward edge condition. -/
  liftMove : ∀ x z, z ∈ H.options (fn x) → ∃ y ∈ G.options x, fn y = z

instance : Category Game.{u} where
  Hom := GameHom
  id G := ⟨id, fun _ _ h => h, fun _ z hz => ⟨z, hz, rfl⟩⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x y h => g.preserve _ _ (f.preserve x y h), by
    intro x z hz
    obtain ⟨w, hw, rfl⟩ := g.liftMove _ _ hz
    obtain ⟨y, hy, rfl⟩ := f.liftMove _ _ hw
    exact ⟨y, hy, rfl⟩⟩

theorem GameHom.comp_apply {G H K : Game.{u}} (f : G ⟶ H) (g : H ⟶ K) (x : G.Position) :
    (f ≫ g).fn x = g.fn (f.fn x) := rfl

open Classical in
/-- Edge preservation and lifting together say that successor sets commute with direct image. -/
theorem GameHom.image_options {G H : Game} (f : GameHom G H) (x : G.Position) :
    (G.options x).image f.fn = H.options (f.fn x) := by
  ext z
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ f.preserve x y hy, f.liftMove x z⟩

/-- The full subcategory cut out by the universal recursion property. -/
abbrev RecCoalg := ObjectProperty.FullSubcategory (C := Endofunctor.Coalgebra finitePowerset.{u})
  Recursive

/-- Send a game to its neighborhood coalgebra and a game morphism to its underlying function. -/
noncomputable abbrev comparison : Game.{u} ⥤ RecCoalg.{u} where
  obj G := ⟨G.coalgebra, (recursive_iff_wellFounded _).mpr
    (wellFounded_iff_isEmpty_descending_chain.mpr G.finiteTime)⟩
  map f := ObjectProperty.homMk
    { f := ↾f.fn
      h := by
        apply ConcreteCategory.hom_ext
        intro x
        exact f.image_options x }

instance : comparison.{u}.Faithful where
  map_injective {G H} {f g} h := by
    apply GameHom.ext
    funext x
    exact congrArg (fun k : comparison.obj G ⟶ comparison.obj H => k.hom.f x) h

instance : comparison.{u}.Full where
  map_surjective {G H} k := by
    classical
    let f : G.Position → H.Position := fun x => k.hom.f x
    have eqn (x : G.Position) : (G.options x).image f = H.options (f x) :=
      ConcreteCategory.congr_hom k.hom.h x
    refine ⟨⟨f, ?_, ?_⟩, rfl⟩
    · intro x y hy
      rw [← eqn]
      exact Finset.mem_image_of_mem _ hy
    · intro x z hz
      rw [← eqn, Finset.mem_image] at hz
      exact hz

instance : comparison.{u}.EssSurj where
  mem_essImage C := by
    let G : Game := ⟨C.obj.V, C.obj.str,
      wellFounded_iff_isEmpty_descending_chain.mp ((recursive_iff_wellFounded _).mp C.property)⟩
    refine ⟨G, ⟨eqToIso ?_⟩⟩
    rfl

instance : comparison.{u}.IsEquivalence := {}

/-- Theorem 3.14: games and recursive finite-powerset coalgebras form equivalent categories. -/
noncomputable def gamesEquivalence : Game.{u} ≌ RecCoalg.{u} := comparison.asEquivalence

/-- A nonterminal game: a single legal move from true to false. -/
example : ∃ (G : Game.{0}) (x y : G.Position), y ∈ G.options x ∧ x ≠ y := by
  let moves : Bool → Finset Bool := fun b => if b then {false} else ∅
  have wf : WellFounded (fun y x => y ∈ moves x) := by
    apply Subrelation.wf (r := fun y x => y.toNat < x.toNat) _ (measure Bool.toNat).wf
    intro y x hy
    cases x <;> cases y <;> simp_all [moves, Bool.toNat]
  exact ⟨⟨Bool, moves, wellFounded_iff_isEmpty_descending_chain.mp wf⟩, true, false,
    by simp [moves], Bool.noConfusion⟩

end Papers.arxiv_2510_22886
