/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Values
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # Subgames, finite generation and equalizers -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits
universe u

/-- Definition B.3. A subset closed under all legal moves. -/
@[expose] def IsSubgame (G : Game.{u}) (S : Set G.Position) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ G.options x → y ∈ S

theorem range_isSubgame {G H : Game.{u}} (f : GameHom G H) : IsSubgame H (Set.range f.fn) := by
  rintro _ ⟨x, rfl⟩ y hy
  obtain ⟨z, _, h⟩ := f.liftMove x y hy
  exact ⟨z, h⟩

theorem preimage_isSubgame {G H : Game.{u}} (f : GameHom G H) {S : Set H.Position}
    (h : IsSubgame H S) : IsSubgame G (f.fn ⁻¹' S) :=
  fun _ hx _ hy => h hx (f.preserve _ _ hy)

/-- Definition B.16. A path may have length zero. -/
abbrev Reach (G : Game.{u}) : G.Position → G.Position → Prop :=
  Relation.ReflTransGen (fun x y => y ∈ G.options x)

theorem IsSubgame.reach {G : Game.{u}} {S : Set G.Position} (h : IsSubgame G S)
    {x y} (hx : x ∈ S) (p : Reach G x y) : y ∈ S := by
  induction p with
  | refl => exact hx
  | tail _ hstep ih => exact h ih hstep

/-- The lower closure of a set of positions. -/
def generated (G : Game.{u}) (S : Set G.Position) : Set G.Position :=
  {y | ∃ x ∈ S, Reach G x y}

theorem generated_subgame (G : Game.{u}) (S : Set G.Position) : IsSubgame G (generated G S) := by
  rintro _ ⟨x, hx, h⟩ _ hy
  exact ⟨x, hx, h.tail hy⟩

theorem subset_generated (G : Game.{u}) (S : Set G.Position) : S ⊆ generated G S :=
  fun x hx => ⟨x, hx, .refl⟩

theorem generated_le {G : Game.{u}} {S T : Set G.Position} (hT : IsSubgame G T) :
    generated G S ⊆ T ↔ S ⊆ T :=
  ⟨(subset_generated G S).trans, fun h _ ⟨_, hx, p⟩ => hT.reach (h hx) p⟩

/-- The largest subgame within a subset. -/
def interior (G : Game.{u}) (S : Set G.Position) : Set G.Position :=
  {x | ∀ y, Reach G x y → y ∈ S}

theorem interior_subgame (G : Game.{u}) (S : Set G.Position) : IsSubgame G (interior G S) :=
  fun _ hx _ hy z p => hx z (p.head hy)

theorem interior_subset (G : Game.{u}) (S : Set G.Position) : interior G S ⊆ S :=
  fun x h => h x .refl

theorem le_interior {G : Game.{u}} {S T : Set G.Position} (hT : IsSubgame G T) :
    T ⊆ interior G S ↔ T ⊆ S :=
  ⟨fun h => h.trans (interior_subset G S), fun h _ hx _ p => h (hT.reach hx p)⟩

/-- Finite branching and finite time imply finiteness of every accessible cone. -/
theorem reachable_finite (G : Game.{u}) (x : G.Position) : {y | Reach G x y}.Finite := by
  have wf : WellFounded (fun y x => y ∈ G.options x) :=
    wellFounded_iff_isEmpty_descending_chain.mpr G.finiteTime
  induction x using wf.induction with
  | h x ih =>
    have hu := (G.options x).finite_toSet.biUnion (t := fun z => {y | Reach G z y}) ih
    apply (hu.insert x).subset
    intro y hy
    rcases hy.cases_head with rfl | ⟨z, hz, hzy⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨z, hz, hzy⟩)

/-- Lemma B.6. A finite set generates a finite subgame. -/
theorem generated_finite (G : Game.{u}) {S : Set G.Position} (hS : S.Finite) :
    (generated G S).Finite := by
  apply (hS.biUnion (t := fun z => {y | Reach G z y}) (fun z _ => reachable_finite G z)).subset
  exact fun _ ⟨x, hx, p⟩ => Set.mem_iUnion₂.mpr ⟨x, hx, p⟩

open Classical in
/-- Restriction to a subgame, with exactly the inherited moves. -/
noncomputable abbrev restrictGame (G : Game.{u}) (S : Set G.Position) (h : IsSubgame G S) :
    Game.{u} where
  Position := S
  options x := (G.options x.val).attach.image (fun y => ⟨y.val, h x.property y.property⟩)
  finiteTime := ⟨fun p => G.finiteTime.false ⟨fun n => (p.val n).val, fun n => by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (p.property n)
    -- Project the descending chain in the subtype to the ambient positions.
    change (p.val (n + 1)).val ∈ G.options _
    rw [← hy]
    exact y.property⟩⟩

theorem restrict_move {G : Game.{u}} {S : Set G.Position} (h : IsSubgame G S) (x y : S) :
    y ∈ (restrictGame G S h).options x ↔ y.val ∈ G.options x.val := by
  classical
  dsimp only [restrictGame]
  constructor
  · intro hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    exact t.property
  · intro hy
    exact Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach .., Subtype.ext rfl⟩

/-- Inclusion of the inherited subgame. -/
@[expose]
noncomputable def subgameInclusion {G : Game.{u}} {S : Set G.Position} (h : IsSubgame G S) :
    GameHom (restrictGame G S h) G where
  fn := Subtype.val
  preserve x y := (restrict_move h x y).mp
  liftMove x y hy := ⟨⟨y, h x.property hy⟩, (restrict_move h _ _).mpr hy, rfl⟩

/-- Factor through any subgame containing the image. -/
@[expose] noncomputable def restrictRange {G H : Game.{u}} {S : Set H.Position} (h : IsSubgame H S)
    (f : GameHom G H) (hf : ∀ x, f.fn x ∈ S) : GameHom G (restrictGame H S h) where
  fn x := ⟨f.fn x, hf x⟩
  preserve x y hy := (restrict_move h _ _).mpr (f.preserve x y hy)
  liftMove x y hy := by
    obtain ⟨t, ht, e⟩ := f.liftMove x y.val ((restrict_move h _ _).mp hy)
    exact ⟨t, ht, Subtype.ext e⟩

/-- Lemma B.22. The equalizer removes all positions from which the two maps may disagree. -/
@[expose] noncomputable def gameEqualizer {G H : Game.{u}} (f g : G ⟶ H) :
    LimitCone (parallelPair f g) := by
  let S : Set G.Position := {x | f.fn x = g.fn x}
  let h := interior_subgame G S
  let k : restrictGame G _ h ⟶ G := subgameInclusion h
  have e : k ≫ f = k ≫ g := GameHom.ext (funext (fun x => interior_subset G S x.property))
  refine ⟨Fork.ofι k e, Fork.IsLimit.mk _ (fun s => restrictRange h s.ι ?_) (fun _ => rfl) ?_⟩
  · intro x
    apply (le_interior (range_isSubgame s.ι)).mpr _ (Set.mem_range_self x)
    rintro _ ⟨t, rfl⟩
    exact congrArg (fun j : s.pt ⟶ H => j.fn t) s.condition
  · intro s m hm
    apply GameHom.ext
    funext x
    exact Subtype.ext (congrArg (fun j : s.pt ⟶ G => j.fn x) hm)

end Papers.arxiv_2510_22886
