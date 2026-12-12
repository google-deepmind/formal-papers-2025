/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Comonadic
public import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Presentable.Finite

/-! # Finite games and filtered colimits -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits Opposite
universe u

attribute [local instance] positionsComonadic Cardinal.fact_isRegular_aleph0

/-- Lemma B.2. Creation of small colimits follows from comonadicity. -/
noncomputable instance : CreatesColimitsOfSize.{u, u} positions.{u} :=
  comonadicCreatesColimits positions

instance : HasColimitsOfSize.{u, u} Game.{u} :=
  hasColimits_of_hasColimits_createsColimits positions

open Classical in
/-- Strict creation in B.2: the prescribed set colimit carries a unique move function
compatible with all the cocone legs, and this move function has finite time. -/
theorem strictColimitOptions {J : Type u} [SmallCategory J] (D : J ⥤ Game.{u})
    (c : Cocone (D ⋙ positions)) (hc : IsColimit c) :
    ∃! o : c.pt → Finset c.pt,
      IsEmpty {p : ℕ → c.pt // ∀ n, p (n+1) ∈ o (p n)} ∧
      ∀ j x, o (c.ι.app j x) = ((D.obj j).options x).image (c.ι.app j) := by
  let t := liftColimit (K := D) (F := positions) hc
  let i := liftedColimitMapsToOriginal (K := D) (F := positions) hc
  let e : t.pt.Position ≃ c.pt := (Cocone.forget _ |>.mapIso i).toEquiv
  have leg (j : J) (x : (D.obj j).Position) : e ((t.ι.app j).fn x) = c.ι.app j x :=
    types_congr_hom (i.hom.w j) x
  let o (x : c.pt) := (t.pt.options (e.symm x)).map e.toEmbedding
  have ho (j : J) (x : (D.obj j).Position) :
      o (c.ι.app j x) = ((D.obj j).options x).image (c.ι.app j) := by
    rw [← leg]
    dsimp only [o]
    have h : ((D.obj j).options x).image (t.ι.app j).fn = t.pt.options ((t.ι.app j).fn x) :=
      (t.ι.app j).image_options x
    rw [e.symm_apply_apply, ← h,
      Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr (fun y _ => leg j y)
  refine ⟨o, ⟨⟨fun p => t.pt.finiteTime.false ⟨e.symm ∘ p.val, fun n => ?_⟩⟩, ho⟩, ?_⟩
  · obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp (p.property n)
    -- The embedding used to transport the move set acts by the colimit equivalence.
    change e y = p.val (n+1) at eq
    simpa [← eq] using hy
  · intro opts h
    funext x
    obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    exact (h.right j z).trans (ho j z).symm

private theorem finite_type_presentable (T : Type u) [Finite T] : IsFinitelyPresentable.{u} T :=
  (hasCardinalLT_of_finite T Cardinal.aleph0 le_rfl).isCardinalPresentable

variable {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ Game.{u}}
  {c : Cocone D} (hc : IsColimit c)

include hc in
/-- All identifications among a finite set of positions occur at a single later stage. -/
theorem eventual_kernel {i : J} (T : Set (D.obj i).Position) (hT : T.Finite) :
    ∃ (j : J) (k : i ⟶ j), ∀ x ∈ T, ∀ y ∈ T, (c.ι.app i).fn x = (c.ι.app i).fn y →
      (D.map k).fn x = (D.map k).fn y := by
  let E := {p : T × T // (c.ι.app i).fn p.fst.val = (c.ι.app i).fn p.snd.val}
  let _ := hT.to_subtype
  have _ : IsFinitelyPresentable.{u} E := finite_type_presentable E
  let K := D ⋙ positions
  let C := positions.mapCocone c
  let A : E ⟶ K.obj i := ↾(fun p => p.val.fst.val)
  let B : E ⟶ K.obj i := ↾(fun p => p.val.snd.val)
  have e : A ≫ C.ι.app i = B ≫ C.ι.app i := ConcreteCategory.hom_ext _ _ Subtype.property
  have h := isColimitOfPreserves (coyoneda.obj (op E)) (isColimitOfPreserves positions hc)
  obtain ⟨j, k, he⟩ := (Types.FilteredColimit.isColimit_eq_iff' h A B).mp e
  exact ⟨j, k, fun x hx y hy e => types_congr_hom he (⟨(⟨x, hx⟩, ⟨y, hy⟩), e⟩ : E)⟩

include hc in
/-- A morphism from a finite game to a filtered colimit lifts to some stage. -/
theorem finite_game_lift {G : Game.{u}} [Finite G.Position] (f : G ⟶ c.pt) :
    ∃ (j : J) (h : G ⟶ D.obj j), h ≫ c.ι.app j = f := by
  classical
  have _ : IsFinitelyPresentable.{u} G.Position := finite_type_presentable _
  obtain ⟨i, u, he⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitOfPreserves positions hc) (positions.map f)
  let T := generated (D.obj i) (Set.range u)
  have ht : T.Finite := generated_finite _ (Set.finite_range u)
  have hu (x) : u x ∈ T := subset_generated _ _ (Set.mem_range_self x)
  obtain ⟨j, k, hker⟩ := eventual_kernel hc T ht
  let v := (D.map k).fn
  have e (x) : (c.ι.app i).fn (u x) = f.fn x := types_congr_hom he x
  have hopt (x) : ((G.options x).image u).image (c.ι.app i).fn =
      ((D.obj i).options (u x)).image (c.ι.app i).fn := by
    rw [Finset.image_image, (c.ι.app i).image_options, e]
    dsimp only [Functor.const_obj_obj]
    rw [← f.image_options]
    exact Finset.image_congr (fun z _ => e z)
  have eqImages {S R : Finset (D.obj i).Position} (hS : ∀ x ∈ S, x ∈ T)
      (hR : ∀ x ∈ R, x ∈ T) (ee : S.image (c.ι.app i).fn = R.image (c.ι.app i).fn) :
      S.image v ⊆ R.image v := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp (ee ▸ Finset.mem_image_of_mem (c.ι.app i).fn hx)
    exact Finset.mem_image.mpr ⟨y, hy, hker y (hR _ hy) x (hS _ hx) ey⟩
  let g : G ⟶ D.obj j := ofImage (v ∘ u) (fun x => by
    rw [← Finset.image_image]
    dsimp only [Function.comp_apply, v]
    rw [← (D.map k).image_options]
    have hS : ∀ z ∈ (G.options x).image u, z ∈ T := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      exact hu w
    have hR : ∀ z ∈ (D.obj i).options (u x), z ∈ T :=
      fun _ h => generated_subgame _ _ (hu x) h
    exact Finset.Subset.antisymm (eqImages hS hR (hopt x)) (eqImages hR hS (hopt x).symm))
  exact ⟨j, g, GameHom.ext (funext (fun x =>
    (congrArg (fun h : D.obj i ⟶ c.pt => h.fn (u x)) (c.w k)).trans (e x)))⟩

/-- The finite-to-presentable implication of Lemma B.8. -/
theorem finite_game_presentable (G : Game.{u}) [Finite G.Position] :
    IsFinitelyPresentable.{u} G := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  constructor
  intro J _ _
  refine ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  apply Types.FilteredColimit.isColimitOf
  · intro f
    obtain ⟨i, g, h⟩ := finite_game_lift hc f
    exact ⟨i, g, h.symm⟩
  · intro i j f g e
    have _ : IsFinitelyPresentable.{u} G.Position := finite_type_presentable _
    have h := isColimitOfPreserves positions hc
    obtain ⟨k, a, b, eq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit h (positions.map f)
      (positions.map g) (congrArg positions.map e)
    exact ⟨k, a, b, GameHom.ext (funext (fun x => types_congr_hom eq x))⟩

end Papers.arxiv_2510_22886
