/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Subgames
public import Papers.arxiv_2510_22886.Bouton
public import Mathlib.Data.Fintype.EquivFin

/-! # Labelled hereditarily finite sets and the cofree game -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u
variable {A : Type u}

/-- Finite labelled trees with ordered, possibly repeated children. -/
inductive LabelTree (A : Type u) where
  | node (label : A) (arity : ℕ) (child : Fin arity → LabelTree A)

/-- The label at the root. -/
@[expose] def LabelTree.label : LabelTree A → A
  | .node a _ _ => a

open Classical in
/-- The set of one-step subtrees. -/
@[expose] noncomputable def LabelTree.options : LabelTree A → Finset (LabelTree A)
  | .node _ _ f => Finset.univ.image f

/-- A natural bound on the length of a branch. -/
@[expose] def LabelTree.height : LabelTree A → ℕ
  | .node _ _ f => Finset.univ.sup (fun i => (f i).height) + 1

theorem LabelTree.height_lt {t s : LabelTree A} (h : s ∈ t.options) : s.height < t.height := by
  classical
  cases t with
  | node a n f =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (f j).height) (Finset.mem_univ i))

/-- A canonical enumeration of a finite set of children, used throughout the construction. -/
noncomputable def makeNode (a : A) (s : Finset (LabelTree A)) : LabelTree A :=
  .node a s.card (fun i => (s.equivFin.symm i).val)

@[simp] theorem makeNode_options (a : A) (s : Finset (LabelTree A)) :
    (makeNode a s).options = s := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (s.equivFin.symm i).property
  · intro ht
    exact Finset.mem_image.mpr ⟨s.equivFin ⟨t, ht⟩, Finset.mem_univ _, by simp⟩

/-- The presentation before canonicalizing the children. -/
noncomputable abbrev treeGame (A : Type u) : Game.{u} where
  Position := LabelTree A
  options := LabelTree.options
  finiteTime := (wellFounded_iff_isEmpty_descending_chain
    (r := fun y x : LabelTree A => y ∈ x.options)).mp
    (Subrelation.wf (r := fun y x : LabelTree A => y.height < x.height)
      (fun h => LabelTree.height_lt h) (measure LabelTree.height).wf)

open Classical in
theorem decorate_unique (G : Game.{u}) (l : G.Position → A) :
    ∃! f : G.Position → LabelTree A, ∀ x, f x = makeNode (l x) ((G.options x).image f) :=
  unique_foldWith_of_wf _ (wellFounded_iff_isEmpty_descending_chain.2 G.finiteTime)
    (fun x => makeNode (l x))

/-- Recursively decorate every accessible position and canonicalize its set of children. -/
@[expose]
noncomputable def decorate (G : Game.{u}) (l : G.Position → A) : G.Position → LabelTree A :=
  (decorate_unique G l).exists.choose

open Classical in
theorem decorate_eq (G : Game.{u}) (l : G.Position → A) (x) :
    decorate G l x = makeNode (l x) ((G.options x).image (decorate G l)) :=
  (decorate_unique G l).exists.choose_spec x

@[simp] theorem decorate_label (G : Game.{u}) (l : G.Position → A) (x) :
    (decorate G l x).label = l x := by rw [decorate_eq]; rfl

/-- The labelled unfolding as a game morphism. -/
@[expose]
noncomputable def treeDecoration (G : Game.{u}) (l : G.Position → A) : GameHom G (treeGame A) :=
  ofImage (decorate G l) (fun x => by
    change _ = (decorate G l x).options
    rw [decorate_eq G l x, makeNode_options])

theorem decorate_comp {G H : Game.{u}} (f : GameHom G H) (l : H.Position → A) :
    decorate H l ∘ f.fn = decorate G (l ∘ f.fn) := by
  classical
  apply (decorate_unique G _).unique _ (decorate_eq G _)
  intro x
  change decorate H l (f.fn x) = _
  rw [decorate_eq H l (f.fn x), ← f.image_options, Finset.image_image]
  rfl

/-- Normalization removes order and multiplicity recursively. -/
noncomputable abbrev normalizeTree (A : Type u) := treeDecoration (treeGame A) LabelTree.label

/-- Definition B.13. Normal forms represent labelled hereditarily finite sets. -/
noncomputable abbrev cofreeGame (A : Type u) :=
  restrictGame (treeGame A) _ (range_isSubgame (normalizeTree A))

/-- Canonical trees are fixed by normalization. -/
theorem normalize_fixed (t : (cofreeGame A).Position) : (normalizeTree A).fn t.val = t.val := by
  obtain ⟨x, hx⟩ := t.property
  rw [← hx]
  have e := congrFun (decorate_comp (normalizeTree A) LabelTree.label) x
  have h : LabelTree.label ∘ (normalizeTree A).fn = LabelTree.label :=
    funext (decorate_label (treeGame A) LabelTree.label)
  rw [h] at e
  exact e

/-- Extend a labelling uniquely to a morphism of games. -/
@[expose]
noncomputable def cofreeLift (G : Game.{u}) (l : G.Position → A) : GameHom G (cofreeGame A) :=
  restrictRange _ (treeDecoration G l) (fun x => by
    refine ⟨decorate G l x, ?_⟩
    have e := congrFun (decorate_comp (treeDecoration G l) LabelTree.label) x
    have h : LabelTree.label ∘ (treeDecoration G l).fn = l := funext (decorate_label G l)
    rw [h] at e
    exact e)

/-- A map to a cofree game is determined by the observed label. -/
theorem cofreeLift_unique (G : Game.{u}) (f : G ⟶ cofreeGame A) :
    cofreeLift G (fun x => (f.fn x).val.label) = f := by
  let j : cofreeGame A ⟶ treeGame A := subgameInclusion _
  apply GameHom.ext
  funext x
  apply Subtype.ext
  exact (congrFun (decorate_comp (f ≫ j) LabelTree.label) x).symm.trans (normalize_fixed (f.fn x))

/-- The hom-set bijection of Proposition B.14. -/
@[expose]
noncomputable def cofreeEquiv (G : Game.{u}) (A : Type u) :
    (positions.obj G ⟶ A) ≃ (G ⟶ cofreeGame A) where
  toFun f := cofreeLift G f
  invFun f := ↾(fun x => (f.fn x).val.label)
  left_inv f := ConcreteCategory.hom_ext _ _ (decorate_label G f)
  right_inv f := cofreeLift_unique G f

theorem cofreeEquiv_natural (X Y : Game.{u}) (A : Type u) (f : X ⟶ Y) (g : positions.obj Y ⟶ A) :
    cofreeEquiv X A (positions.map f ≫ g) = f ≫ cofreeEquiv Y A g :=
  GameHom.ext (funext (fun x => Subtype.ext (congrFun (decorate_comp f g) x).symm))

/-- Proposition B.14. The forgetful functor is left adjoint to the labelled-game functor. -/
noncomputable def cofreeAdjunction :
    positions.{u} ⊣ Adjunction.rightAdjointOfEquiv cofreeEquiv cofreeEquiv_natural :=
  Adjunction.adjunctionOfEquivRight cofreeEquiv cofreeEquiv_natural

end Papers.arxiv_2510_22886
