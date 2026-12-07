module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Markus Lohmayer, "Directories:
   A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems
   Theory", arXiv:2504.19389, https://arxiv.org/abs/2504.19389v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19389.DtryCartesian
public import Papers.arxiv_2504_19389.BoffFactorization
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration

/-!
# Formal Theory of Monads, `LCC`, Internal Categories, and Span Promonads

Formalization of Appendix B Definitions 2184, 2210, 2228, Examples 2202, 2206, Proposition 2224,
Theorem 2232, and the 2-category / span-promonad description of `InternalCategory C`
(`directories.tex` lines 2184–2295) from Owen Lynch and Markus Lohmayer, *"Directories: A
Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"*
(`arXiv:2504.19389v2`).

## Main declarations

* `mapMonad_of_pseudofunctor`, `catInternalMonadEquivMonad`, `StrictTwoCatObj`,
  `catStrictTwoCatObj`, `catEndoTwoMonadEquivCatTwoMonad`: formal monads in `Bicategory`, `Cat`,
  and `StrictTwoCatObj`.
* `LocallyCartesianCat`, `CartesianFunctor`, `CartesianNatTrans`,
  `instBicategoryLocallyCartesianCat`, `instStrictBicategoryLocallyCartesianCat`,
  `lccMonadEquivCartesianMonad`: the strict 2-category `LCC` and cartesian monads.
* `InternalNatTrans`, `InternalFunctorHom`, `instBicategoryInternalCategory`,
  `instStrictBicategoryInternalCategory`, `SpanPromonad`, `spanPromonadEquivInternalCategory`,
  `mapInternalCategory`, `mapInternalCategory_compGeneralized`, `mapInternalFunctor`,
  `mapInternalNatTrans`, `internalCatToSmallCatObj`, `internalFunctorToFunctor`,
  `internalNatTransToNatTrans`, `internalCatTypeToCat`: strict 2-category of internal categories,
  equivalence with span promonads, functorial action of pullback-preserving functors, and
  realization in `Cat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Bicategory
  ConcreteCategory

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Part 2: Appendix B Formal Theory of Monads & `LCC` -/

section FormalMonadsAndLCC

/-- Theorem 2232 (`directories.tex` lines 2232–2234): any pseudofunctor (and in particular any
strict 2-functor) `F : B ⥤ᵖ D` maps a monad `(X, S, η, μ)` in `B` (`Bicategory.Monad S`,
Definition 2184) to a monad `(F.obj X, F.map S, F(η), F(μ))` in `D`. -/
abbrev mapMonad_of_pseudofunctor {B : Type u₁} [Bicategory.{v₁, u₂} B]
    {D : Type u₃} [Bicategory.{v₂, v₃} D] (F : B ⥤ᵖ D) {X : B} (S : X ⟶ X)
    [Bicategory.Monad S] : Bicategory.Monad (F.map S) :=
  F.mapMonad S

/-- Example 2202 (`directories.tex` lines 2202–2204): a monad on `C` in the 2-category `Cat.{v, u}`
is equivalent to an ordinary `CategoryTheory.Monad C`. -/
def catInternalMonadEquivMonad (C : Cat.{v, u}) :
    (Σ S : C ⟶ C, Bicategory.Monad S) ≃ CategoryTheory.Monad C where
  toFun m :=
    let _ : Bicategory.Monad m.1 := m.2
    { toFunctor := m.1.toFunctor
      η := (Bicategory.Monad.eta (t := m.1)).toNatTrans
      μ := (Bicategory.Monad.mu (t := m.1)).toNatTrans
      assoc X := by
        have h := congrArg (fun α ↦ α.toNatTrans.app X) (Bicategory.Monad.mu_assoc m.1)
        dsimp [Cat.Hom.toNatTrans_comp] at h
        rwa [Category.id_comp] at h
      left_unit X := by
        have h := congrArg (fun α ↦ α.toNatTrans.app X) (Bicategory.Monad.mu_eta m.1)
        exact h
      right_unit X := by
        have h := congrArg (fun α ↦ α.toNatTrans.app X) (Bicategory.Monad.eta_mu m.1)
        exact h }
  invFun M :=
    ⟨M.toFunctor.toCatHom,
      { one := M.η.toCatHom₂
        mul := M.μ.toCatHom₂
        one_mul := by ext X; exact M.right_unit X
        mul_one := by ext X; exact M.left_unit X
        mul_assoc := by
          ext X
          dsimp [tensorObj_def, whiskerRight_def, whiskerLeft_def, associator_def]
          rw [Category.id_comp]
          exact M.assoc X }⟩
  left_inv := by rintro ⟨⟨F⟩, ⟨⟨η⟩, ⟨μ⟩, _, _, _⟩⟩; rfl
  right_inv := by rintro ⟨F, η, μ, _, _, _⟩; rfl

/-- Bundled strict 2-category object (`2Cat` in Example 2206, `directories.tex` lines 2206–2208). -/
structure StrictTwoCatObj : Type (max u v w + 1) where
  /-- Underlying type of 0-cells. -/
  carrier : Type u
  /-- Underlying bicategory structure on `carrier`. -/
  [bicat : Bicategory.{w, v} carrier]
  /-- Strictness of the underlying bicategory. -/
  [strict : Bicategory.Strict carrier]

scoped[Papers.arxiv_2504_19389] attribute [instance] StrictTwoCatObj.bicat StrictTwoCatObj.strict

/-- Extensionality for `StrictPseudofunctor`s via object equality and heterogeneous equality on
1-morphisms and 2-morphisms. -/
theorem strictPseudofunctor_hext {B₁ : Type*} [Bicategory B₁] {B₂ : Type*} [Bicategory B₂]
    {F G : StrictPseudofunctor B₁ B₂} (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : B₁} (f : x ⟶ y), F.map f ≍ G.map f)
    (hmap₂ : ∀ {x y : B₁} {f g : x ⟶ y} (η : f ⟶ g), F.map₂ η ≍ G.map₂ η) :
    F = G := by
  rcases F with ⟨⟨⟨⟨⟨⟨Fobj, Fmap⟩, Fmap₂⟩, _, _⟩, FmapId, FmapComp, _, _, _, _, _⟩,
    Fmid, Fmideq⟩, Fmc, Fmceq⟩
  rcases G with ⟨⟨⟨⟨⟨⟨Gobj, Gmap⟩, Gmap₂⟩, _, _⟩, GmapId, GmapComp, _, _, _, _, _⟩,
    Gmid, Gmideq⟩, Gmc, Gmceq⟩
  dsimp at hobj hmap hmap₂; subst hobj
  have hm : @Fmap = @Gmap := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (hmap f)
  subst hm
  have hm2 : @Fmap₂ = @Gmap₂ :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun η ↦ eq_of_heq (hmap₂ η)
  subst hm2
  congr
  · funext x; exact (Fmideq x).trans (Gmideq x).symm
  · funext x y z f g; exact (Fmceq f g).trans (Gmceq f g).symm

/-- 1-morphisms in `StrictTwoCatObj`: strict 2-functors (`StrictPseudofunctor`). -/
@[ext]
structure StrictTwoCatHom (B D : StrictTwoCatObj.{w, v, u}) where
  /-- Underlying `StrictPseudofunctor`. -/
  toStrictPseudofunctor : StrictPseudofunctor B.carrier D.carrier

instance instQuiverStrictTwoCatObj : Quiver StrictTwoCatObj.{w, v, u} where
  Hom B D := StrictTwoCatHom B D

/-- Strict 2-natural transformation between 1-morphisms in `StrictTwoCatObj`. -/
@[ext]
structure StrictTwoCatNatTrans {B D : StrictTwoCatObj.{w, v, u}} (F G : B ⟶ D) where
  /-- Component 1-morphisms in `D.carrier`. -/
  app (X : B.carrier) : F.toStrictPseudofunctor.obj X ⟶ G.toStrictPseudofunctor.obj X
  /-- 1-naturality with respect to 1-morphisms in `B.carrier`. -/
  naturality {X Y : B.carrier} (f : X ⟶ Y) :
    F.toStrictPseudofunctor.map f ≫ app Y = app X ≫ G.toStrictPseudofunctor.map f
  /-- Strict 2-naturality with respect to 2-morphisms in `B.carrier`. -/
  twoNatural {X Y : B.carrier} {f g : X ⟶ Y} (η : f ⟶ g) :
    F.toStrictPseudofunctor.map₂ η ▷ app Y ≫ eqToHom (naturality g) =
      eqToHom (naturality f) ≫ app X ◁ G.toStrictPseudofunctor.map₂ η

/-- Underlying 1-categorical `NatTrans` of a `StrictTwoCatNatTrans`. -/
def StrictTwoCatNatTrans.toNatTrans {B D : StrictTwoCatObj.{w, v, u}} {F G : B ⟶ D}
    (τ : StrictTwoCatNatTrans F G) :
    F.toStrictPseudofunctor.toFunctor ⟶ G.toStrictPseudofunctor.toFunctor where
  app := τ.app
  naturality _ _ f := τ.naturality f

instance instQuiverStrictTwoCatHom (B D : StrictTwoCatObj.{w, v, u}) : Quiver (B ⟶ D) where
  Hom F G := StrictTwoCatNatTrans F G

/-- Strict 2-naturality of the identity transformation on `F`. -/
lemma StrictTwoCatNatTrans.twoNatural_id {B D : StrictTwoCatObj.{w, v, u}} (F : B ⟶ D)
    {X Y : B.carrier} {f g : X ⟶ Y} (η : f ⟶ g) :
    F.toStrictPseudofunctor.map₂ η ▷ 𝟙 (F.toStrictPseudofunctor.obj Y) ≫
        eqToHom ((Category.comp_id _).trans (Category.id_comp _).symm) =
      eqToHom ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        𝟙 (F.toStrictPseudofunctor.obj X) ◁ F.toStrictPseudofunctor.map₂ η := by
  rw [whiskerRight_id, id_whiskerLeft, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso]
  simp only [eqToIso.inv, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Strict 2-naturality of the vertical composite `τ ≫ σ`. -/
lemma StrictTwoCatNatTrans.twoNatural_comp {B D : StrictTwoCatObj.{w, v, u}} {F G H : B ⟶ D}
    (τ : StrictTwoCatNatTrans F G) (σ : StrictTwoCatNatTrans G H)
    {X Y : B.carrier} (f g : X ⟶ Y) (η : f ⟶ g)
    (hfg : ∀ h : X ⟶ Y, F.toStrictPseudofunctor.map h ≫ (τ.app Y ≫ σ.app Y) =
      (τ.app X ≫ σ.app X) ≫ H.toStrictPseudofunctor.map h) :
    F.toStrictPseudofunctor.map₂ η ▷ (τ.app Y ≫ σ.app Y) ≫ eqToHom (hfg g) =
      eqToHom (hfg f) ≫ (τ.app X ≫ σ.app X) ◁ H.toStrictPseudofunctor.map₂ η := by
  let F' := F.toStrictPseudofunctor; let G' := G.toStrictPseudofunctor
  let H' := H.toStrictPseudofunctor
  have h1 : F'.map₂ η ▷ (τ.app Y ≫ σ.app Y) =
      (α_ (F'.map f) (τ.app Y) (σ.app Y)).inv ≫ (F'.map₂ η ▷ τ.app Y) ▷ σ.app Y ≫
        (α_ (F'.map g) (τ.app Y) (σ.app Y)).hom := by bicategory
  rw [h1, Strict.associator_eqToIso, Strict.associator_eqToIso]
  simp only [eqToIso.inv, eqToIso.hom, Category.assoc]
  have h2 : (F'.map₂ η ▷ τ.app Y) ▷ σ.app Y =
      ((F'.map₂ η ▷ τ.app Y ≫ eqToHom (τ.naturality g)) ≫
        eqToHom (τ.naturality g).symm) ▷ σ.app Y := by simp
  rw [h2, τ.twoNatural η]
  simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  have hwhisk : (τ.app X ◁ G'.map₂ η) ▷ σ.app Y =
      eqToHom (Strict.assoc (τ.app X) (G'.map f) (σ.app Y)) ≫ τ.app X ◁ (G'.map₂ η ▷ σ.app Y) ≫
        eqToHom (Strict.assoc (τ.app X) (G'.map g) (σ.app Y)).symm := by
    have hw := whisker_assoc (τ.app X) (G'.map₂ η) (σ.app Y)
    rw [Strict.associator_eqToIso, Strict.associator_eqToIso] at hw
    simpa only [eqToIso.hom, eqToIso.inv] using hw
  rw [hwhisk]
  have hleft : τ.app X ◁ (G'.map₂ η ▷ σ.app Y) =
      τ.app X ◁ ((G'.map₂ η ▷ σ.app Y ≫ eqToHom (σ.naturality g)) ≫
        eqToHom (σ.naturality g).symm) := by simp
  rw [hleft, σ.twoNatural η]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  have hc : (τ.app X ≫ σ.app X) ◁ H'.map₂ η =
      eqToHom (Strict.assoc (τ.app X) (σ.app X) (H'.map f)) ≫
        τ.app X ◁ (σ.app X ◁ H'.map₂ η) ≫
        eqToHom (Strict.assoc (τ.app X) (σ.app X) (H'.map g)).symm := by
    have hw := comp_whiskerLeft (τ.app X) (σ.app X) (H'.map₂ η)
    rw [Strict.associator_eqToIso, Strict.associator_eqToIso] at hw
    simpa only [eqToIso.hom, eqToIso.inv] using hw
  dsimp [H'] at hc ⊢
  rw [hc]; simp only [eqToHom_trans_assoc]

instance instCategoryStrictPseudofunctorHom (B D : StrictTwoCatObj.{w, v, u}) :
    Category (B ⟶ D) where
  id F :=
    { app X := 𝟙 (F.toStrictPseudofunctor.obj X)
      naturality f := (Category.comp_id _).trans (Category.id_comp _).symm
      twoNatural η := StrictTwoCatNatTrans.twoNatural_id F η }
  comp τ σ :=
    { app X := τ.app X ≫ σ.app X
      naturality f := by
        rw [← Category.assoc, τ.naturality f, Category.assoc, σ.naturality f, ← Category.assoc]
      twoNatural {_ _ f g} η := StrictTwoCatNatTrans.twoNatural_comp τ σ f g η fun h ↦ by
        rw [← Category.assoc, τ.naturality h, Category.assoc, σ.naturality h, ← Category.assoc] }
  id_comp _ := StrictTwoCatNatTrans.ext (funext fun _ ↦ Category.id_comp _)
  comp_id _ := StrictTwoCatNatTrans.ext (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := StrictTwoCatNatTrans.ext (funext fun _ ↦ Category.assoc _ _ _)

@[simp] lemma StrictTwoCatNatTrans.id_app {B D : StrictTwoCatObj.{w, v, u}} (F : B ⟶ D)
    (X : B.carrier) : (𝟙 F : F ⟶ F).app X = 𝟙 (F.toStrictPseudofunctor.obj X) := rfl

@[simp] lemma StrictTwoCatNatTrans.comp_app {B D : StrictTwoCatObj.{w, v, u}} {F G H : B ⟶ D}
    (τ : F ⟶ G) (σ : G ⟶ H) (X : B.carrier) : (τ ≫ σ).app X = τ.app X ≫ σ.app X := rfl

/-- Post-whiskering 2-naturality helper for `StrictTwoCatNatTrans`. -/
lemma StrictTwoCatNatTrans.twoNatural_whiskerRight {A B D : StrictTwoCatObj.{w, v, u}}
    {F G : A ⟶ B} (τ : F ⟶ G) (H : B ⟶ D) {X Y : A.carrier} (f g : X ⟶ Y) (η : f ⟶ g)
    (hfg : ∀ h : X ⟶ Y, (F.1.comp H.1).map h ≫ H.1.map (τ.app Y) =
      H.1.map (τ.app X) ≫ (G.1.comp H.1).map h) :
    (F.1.comp H.1).map₂ η ▷ H.1.map (τ.app Y) ≫ eqToHom (hfg g) =
      eqToHom (hfg f) ≫ H.1.map (τ.app X) ◁ (G.1.comp H.1).map₂ η := by
  have h := congrArg H.1.map₂ (τ.twoNatural η)
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom, H.1.map₂_whisker_right,
    H.1.map₂_whisker_left, StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [eqToHom_comp_iff] at h
  have h2 := congrArg (· ≫ eqToHom (H.1.map_comp (τ.app X) (G.1.map g))) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id] at h2
  exact h2

/-- Explicit 2-isomorphism helper on `StrictTwoCatObj` when object maps are definitionally equal. -/
@[expose]
def StrictTwoCatNatTrans.idAppIsoRefl {B D : StrictTwoCatObj.{w, v, u}}
    {F G : B ⟶ D} (hF : F = G) (hobj : ∀ X, F.1.obj X = G.1.obj X := fun _ ↦ by cases hF; rfl)
    (hmap : ∀ {X Y : B.carrier} (f : X ⟶ Y),
      F.1.map f ≫ eqToHom (hobj Y) = eqToHom (hobj X) ≫ G.1.map f)
    (hmap' : ∀ {X Y : B.carrier} (f : X ⟶ Y),
      G.1.map f ≫ eqToHom (hobj Y).symm = eqToHom (hobj X).symm ≫ F.1.map f) : F ≅ G where
  hom :=
    { app X := eqToHom (hobj X)
      naturality f := hmap f
      twoNatural η := by
        subst hF; simpa only [eqToHom_refl] using StrictTwoCatNatTrans.twoNatural_id F η }
  inv :=
    { app X := eqToHom (hobj X).symm
      naturality f := hmap' f
      twoNatural η := by
        subst hF; simpa only [eqToHom_refl] using StrictTwoCatNatTrans.twoNatural_id F η }
  hom_inv_id := StrictTwoCatNatTrans.ext (funext fun X ↦ eqToHom_trans (hobj X) (hobj X).symm)
  inv_hom_id := StrictTwoCatNatTrans.ext (funext fun X ↦ eqToHom_trans (hobj X).symm (hobj X))

/-- Evaluating `eqToHom` between `StrictTwoCatObj` 1-morphisms on an object. -/
lemma StrictTwoCatNatTrans.eqToHom_app {B D : StrictTwoCatObj.{w, v, u}}
    {F G : B ⟶ D} (h : F = G) (X : B.carrier) :
    (eqToHom h : F ⟶ G).app X = eqToHom (congrArg (fun H ↦ H.1.obj X) h) := by
  subst h; rfl

/-- Strict 2-category (`Bicategory` + `Bicategory.Strict`) structure on `StrictTwoCatObj`
(Example 2206, `directories.tex` lines 2206–2208). -/
instance instBicategoryStrictTwoCatObj : Bicategory StrictTwoCatObj.{w, v, u} where
  id B := ⟨StrictPseudofunctor.id B.carrier⟩
  comp F G := ⟨F.1.comp G.1⟩
  homCategory B D := instCategoryStrictPseudofunctorHom B D
  whiskerLeft {_ _ _} F {_ _} τ :=
    { app X := τ.app (F.1.obj X)
      naturality f := τ.naturality (F.1.map f)
      twoNatural η := τ.twoNatural (F.1.map₂ η) }
  whiskerRight {_ _ _ F G} τ H :=
    { app X := H.1.map (τ.app X)
      naturality f := by
        change H.1.map (F.1.map f) ≫ H.1.map (τ.app _) = H.1.map (τ.app _) ≫ H.1.map (G.1.map f)
        rw [← H.1.map_comp, ← H.1.map_comp, τ.naturality f]
      twoNatural {_ _ f g} η := StrictTwoCatNatTrans.twoNatural_whiskerRight τ H f g η fun h ↦ by
        change H.1.map (F.1.map h) ≫ H.1.map (τ.app _) = H.1.map (τ.app _) ≫ H.1.map (G.1.map h)
        rw [← H.1.map_comp, ← H.1.map_comp, τ.naturality h] }
  associator F G H :=
    StrictTwoCatNatTrans.idAppIsoRefl
      (StrictTwoCatHom.ext (strictPseudofunctor_hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)))
      (fun _ ↦ rfl)
      (fun f ↦ by
        change H.1.map (G.1.map (F.1.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ H.1.map (G.1.map (F.1.map f))
        rw [Category.comp_id, Category.id_comp])
      (fun f ↦ by
        change H.1.map (G.1.map (F.1.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ H.1.map (G.1.map (F.1.map f))
        rw [Category.comp_id, Category.id_comp])
  leftUnitor F :=
    StrictTwoCatNatTrans.idAppIsoRefl
      (StrictTwoCatHom.ext (strictPseudofunctor_hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)))
      (fun _ ↦ rfl)
      (fun f ↦ by change F.1.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.1.map f; rw [Category.comp_id, Category.id_comp])
      (fun f ↦ by change F.1.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.1.map f; rw [Category.comp_id, Category.id_comp])
  rightUnitor F :=
    StrictTwoCatNatTrans.idAppIsoRefl
      (StrictTwoCatHom.ext (strictPseudofunctor_hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)))
      (fun _ ↦ rfl)
      (fun f ↦ by change F.1.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.1.map f; rw [Category.comp_id, Category.id_comp])
      (fun f ↦ by change F.1.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.1.map f; rw [Category.comp_id, Category.id_comp])
  whiskerLeft_id := by intros; exact StrictTwoCatNatTrans.ext rfl
  whiskerLeft_comp := by intros; exact StrictTwoCatNatTrans.ext rfl
  id_whiskerLeft := by
    intro _ _ _ _ τ
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change τ.app x = 𝟙 _ ≫ τ.app x ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  comp_whiskerLeft := by
    intro _ _ _ _ F G _ _ τ
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change τ.app (G.1.obj (F.1.obj x)) = 𝟙 _ ≫ τ.app (G.1.obj (F.1.obj x)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  id_whiskerRight := by
    intro _ _ _ F H; exact StrictTwoCatNatTrans.ext (funext fun x ↦ H.1.map_id (F.1.obj x))
  comp_whiskerRight := by
    intro _ _ _ _ _ _ τ σ H
    exact StrictTwoCatNatTrans.ext (funext fun x ↦ H.1.map_comp (τ.app x) (σ.app x))
  whiskerRight_id := by
    intro _ _ _ _ τ
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change τ.app x = 𝟙 _ ≫ τ.app x ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whiskerRight_comp := by
    intro _ _ _ _ _ _ τ G H
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change H.1.map (G.1.map (τ.app x)) = 𝟙 _ ≫ H.1.map (G.1.map (τ.app x)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whisker_assoc := by
    intro _ _ _ _ F _ _ τ H
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change H.1.map (τ.app (F.1.obj x)) = 𝟙 _ ≫ H.1.map (τ.app (F.1.obj x)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whisker_exchange := by
    intro _ _ _ _ _ _ _ τ σ
    exact StrictTwoCatNatTrans.ext (funext fun x ↦ (σ.naturality (τ.app x)).symm)
  pentagon := by
    intro _ _ _ _ _ F G H I
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change I.1.map (𝟙 (H.1.obj (G.1.obj (F.1.obj x)))) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [I.1.map_id, Category.id_comp, Category.id_comp]
  triangle := by
    intro _ _ _ F G
    refine StrictTwoCatNatTrans.ext (funext fun x ↦ ?_)
    change 𝟙 (G.1.obj (F.1.obj x)) ≫ 𝟙 _ = G.1.map (𝟙 (F.1.obj x))
    rw [G.1.map_id, Category.id_comp]

/-- `StrictTwoCatObj` is a strict bicategory. -/
instance instStrictBicategoryStrictTwoCatObj : Bicategory.Strict StrictTwoCatObj.{w, v, u} where
  id_comp F := StrictTwoCatHom.ext
    (strictPseudofunctor_hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
  comp_id F := StrictTwoCatHom.ext
    (strictPseudofunctor_hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
  assoc F G H := StrictTwoCatHom.ext
    (strictPseudofunctor_hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
  leftUnitor_eqToIso F := by
    refine Iso.ext (StrictTwoCatNatTrans.ext (funext fun x ↦ ?_))
    rw [eqToIso.hom, StrictTwoCatNatTrans.eqToHom_app]; rfl
  rightUnitor_eqToIso F := by
    refine Iso.ext (StrictTwoCatNatTrans.ext (funext fun x ↦ ?_))
    rw [eqToIso.hom, StrictTwoCatNatTrans.eqToHom_app]; rfl
  associator_eqToIso F G H := by
    refine Iso.ext (StrictTwoCatNatTrans.ext (funext fun x ↦ ?_))
    rw [eqToIso.hom, StrictTwoCatNatTrans.eqToHom_app]; rfl

/-- `Cat.{u, u}` packaged as an object of `StrictTwoCatObj`. -/
@[expose]
def catStrictTwoCatObj : StrictTwoCatObj.{u, u, u + 1} :=
  ⟨Cat.{u, u}⟩

/-- Example 2206 (`directories.tex` lines 2206–2208): a monad on `Cat.{v, u}` in the 2-category
`StrictTwoCatObj` of strict 2-categories is equivalent to `CatTwoMonad.{v, u}`. -/
def catEndoTwoMonadEquivCatTwoMonad :
    let cat2 : StrictTwoCatObj.{max v u, max v u, max (v + 1) (u + 1)} := ⟨Cat.{v, u}⟩
    (Σ S : cat2 ⟶ cat2, Bicategory.Monad S) ≃ CatTwoMonad.{v, u} where
  toFun m :=
    let _ : Bicategory.Monad m.1 := m.2
    { toStrictPseudofunctor := m.1.1
      η := ⟨(Bicategory.Monad.eta (t := m.1)).toNatTrans,
        (Bicategory.Monad.eta (t := m.1)).twoNatural⟩
      μ := ⟨(Bicategory.Monad.mu (t := m.1)).toNatTrans,
        (Bicategory.Monad.mu (t := m.1)).twoNatural⟩
      assoc C := by
        have h := congrArg (fun τ ↦ τ.app C) (Bicategory.Monad.mu_assoc m.1)
        change m.1.1.map ((Bicategory.Monad.mu (t := m.1)).app C) ≫
            (Bicategory.Monad.mu (t := m.1)).app C =
          𝟙 _ ≫ (Bicategory.Monad.mu (t := m.1)).app (m.1.1.obj C) ≫
            (Bicategory.Monad.mu (t := m.1)).app C at h
        rwa [Category.id_comp] at h
      left_unit C := congrArg (fun τ ↦ τ.app C) (Bicategory.Monad.mu_eta m.1)
      right_unit C := congrArg (fun τ ↦ τ.app C) (Bicategory.Monad.eta_mu m.1) }
  invFun M :=
    let cat2 : StrictTwoCatObj.{max v u, max v u, max (v + 1) (u + 1)} := ⟨Cat.{v, u}⟩
    let S : cat2 ⟶ cat2 := ⟨M.toStrictPseudofunctor⟩
    ⟨S,
      { one := (⟨M.η.app, fun f ↦ M.η.naturality f, M.η.twoNatural⟩ : 𝟙 cat2 ⟶ S)
        mul := (⟨M.μ.app, fun f ↦ M.μ.naturality f, M.μ.twoNatural⟩ : S ≫ S ⟶ S)
        one_mul := StrictTwoCatNatTrans.ext (funext fun C ↦ M.right_unit C)
        mul_one := StrictTwoCatNatTrans.ext (funext fun C ↦ M.left_unit C)
        mul_assoc := StrictTwoCatNatTrans.ext (funext fun C ↦ by
          change M.toStrictPseudofunctor.map (M.μ.app C) ≫ M.μ.app C =
            𝟙 _ ≫ M.μ.app (M.toStrictPseudofunctor.obj C) ≫ M.μ.app C
          rw [Category.id_comp]; exact M.assoc C) }⟩
  left_inv := by rintro ⟨⟨S⟩, ⟨⟨η, _, _⟩, ⟨μ, _, _⟩, _, _, _⟩⟩; rfl
  right_inv := by rintro ⟨S, ⟨⟨η, _⟩, _⟩, ⟨⟨μ, _⟩, _⟩, _, _, _⟩; rfl

/-- Definition 2210 (`directories.tex` lines 2210–2222): a locally cartesian category (`LCC`
object) is a category equipped with all pullbacks (`HasPullbacks`). -/
structure LocallyCartesianCat : Type (max u v + 1) where
  /-- Underlying object type of the locally cartesian category. -/
  carrier : Type u
  /-- Category structure on `carrier`. -/
  [category : Category.{v} carrier]
  /-- Existence of all pullbacks in `carrier`. -/
  [hasPullbacks : HasPullbacks carrier]

scoped[Papers.arxiv_2504_19389] attribute [instance]
  LocallyCartesianCat.category LocallyCartesianCat.hasPullbacks

/-- Definition 2210: a cartesian functor between locally cartesian categories is a functor
preserving pullbacks (`PreservesLimitsOfShape WalkingCospan`). -/
structure CartesianFunctor (C D : LocallyCartesianCat.{v, u}) where
  /-- Underlying functor `C.carrier ⥤ D.carrier`. -/
  toFunctor : C.carrier ⥤ D.carrier
  /-- Pullback preservation witness. -/
  preservesPullbacks : PreservesLimitsOfShape WalkingCospan toFunctor

scoped[Papers.arxiv_2504_19389] attribute [instance] CartesianFunctor.preservesPullbacks

@[ext]
theorem CartesianFunctor.ext {C D : LocallyCartesianCat.{v, u}} {F G : CartesianFunctor C D}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  rcases F with ⟨F, _⟩; rcases G with ⟨G, _⟩; subst h; rfl

/-- Identity cartesian functor on `C : LocallyCartesianCat`. -/
@[expose]
def CartesianFunctor.id (C : LocallyCartesianCat.{v, u}) : CartesianFunctor C C where
  toFunctor := 𝟭 C.carrier
  preservesPullbacks := inferInstance

/-- Composition of cartesian functors. -/
@[expose]
def CartesianFunctor.comp {A B C : LocallyCartesianCat.{v, u}}
    (F : CartesianFunctor A B) (G : CartesianFunctor B C) : CartesianFunctor A C where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  preservesPullbacks := Limits.comp_preservesLimitsOfShape F.toFunctor G.toFunctor

instance instQuiverLocallyCartesianCat : Quiver LocallyCartesianCat.{v, u} where
  Hom C D := CartesianFunctor C D

/-- Definition 2210: a cartesian natural transformation between cartesian functors is a natural
transformation whose naturality squares are pullbacks (`IsCartesianNatTrans`). -/
@[ext]
structure CartesianNatTrans {C D : LocallyCartesianCat.{v, u}} (F G : CartesianFunctor C D) where
  /-- Underlying natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Cartesianness witness (`IsCartesianNatTrans toNatTrans`). -/
  isCartesian : IsCartesianNatTrans toNatTrans

instance instQuiverCartesianFunctor (C D : LocallyCartesianCat.{v, u}) : Quiver (C ⟶ D) where
  Hom F G := CartesianNatTrans F G

instance instCategoryCartesianFunctor (C D : LocallyCartesianCat.{v, u}) :
    Category (C ⟶ D) where
  id F := ⟨𝟙 F.toFunctor, isCartesianNatTrans_id F.toFunctor⟩
  comp α β := ⟨α.toNatTrans ≫ β.toNatTrans, α.isCartesian.comp β.isCartesian⟩
  id_comp _ := CartesianNatTrans.ext (Category.id_comp _)
  comp_id _ := CartesianNatTrans.ext (Category.comp_id _)
  assoc _ _ _ := CartesianNatTrans.ext (Category.assoc _ _ _)

/-- Lift a natural isomorphism between `F.toFunctor` and `G.toFunctor` to a 2-isomorphism in
`LocallyCartesianCat`. -/
@[expose]
def CartesianNatTrans.isoMk {C D : LocallyCartesianCat.{v, u}} {F G : C ⟶ D}
    (e : F.toFunctor ≅ G.toFunctor) : F ≅ G where
  hom := ⟨e.hom, IsCartesianNatTrans.of_isIso e.hom⟩
  inv := ⟨e.inv, IsCartesianNatTrans.of_isIso e.inv⟩
  hom_inv_id := CartesianNatTrans.ext e.hom_inv_id
  inv_hom_id := CartesianNatTrans.ext e.inv_hom_id

/-- Proposition 2224 (`directories.tex` lines 2224–2226): the 2-category `LCC` of locally
cartesian categories, cartesian functors, and cartesian natural transformations. -/
instance instBicategoryLocallyCartesianCat : Bicategory LocallyCartesianCat.{v, u} where
  id C := CartesianFunctor.id C
  comp F G := F.comp G
  homCategory C D := instCategoryCartesianFunctor C D
  whiskerLeft {_ _ _} F {_ _} α :=
    ⟨Functor.whiskerLeft F.toFunctor α.toNatTrans,
      isCartesianNatTrans_whiskerLeft F.toFunctor α.isCartesian⟩
  whiskerRight {_ _ _ _ _} α H :=
    ⟨Functor.whiskerRight α.toNatTrans H.toFunctor,
      isCartesianNatTrans_whiskerRight α.isCartesian H.toFunctor⟩
  associator F G H := CartesianNatTrans.isoMk
    (Functor.associator F.toFunctor G.toFunctor H.toFunctor)
  leftUnitor F := CartesianNatTrans.isoMk (Functor.leftUnitor F.toFunctor)
  rightUnitor F := CartesianNatTrans.isoMk (Functor.rightUnitor F.toFunctor)
  whiskerLeft_id := by intros; exact CartesianNatTrans.ext rfl
  whiskerLeft_comp := by intros; exact CartesianNatTrans.ext rfl
  id_whiskerLeft := by
    intro _ _ _ _ α
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change α.toNatTrans.app x = 𝟙 _ ≫ α.toNatTrans.app x ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  comp_whiskerLeft := by
    intro _ _ _ _ F G _ _ α
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change α.toNatTrans.app (G.toFunctor.obj (F.toFunctor.obj x)) =
      𝟙 _ ≫ α.toNatTrans.app (G.toFunctor.obj (F.toFunctor.obj x)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  id_whiskerRight := by
    intro _ _ _ F H
    exact CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦
      H.toFunctor.map_id (F.toFunctor.obj x)))
  comp_whiskerRight := by
    intro _ _ _ _ _ _ α β H
    exact CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦
      H.toFunctor.map_comp (α.toNatTrans.app x) (β.toNatTrans.app x)))
  whiskerRight_id := by
    intro _ _ _ _ α
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change α.toNatTrans.app x = 𝟙 _ ≫ α.toNatTrans.app x ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whiskerRight_comp := by
    intro _ _ _ _ _ _ α G H
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change H.toFunctor.map (G.toFunctor.map (α.toNatTrans.app x)) =
      𝟙 _ ≫ H.toFunctor.map (G.toFunctor.map (α.toNatTrans.app x)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whisker_assoc := by
    intro _ _ _ _ F _ _ α H
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change H.toFunctor.map (α.toNatTrans.app (F.toFunctor.obj x)) =
      𝟙 _ ≫ H.toFunctor.map (α.toNatTrans.app (F.toFunctor.obj x)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whisker_exchange := by
    intro _ _ _ _ _ _ _ α β
    exact CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦
      (β.toNatTrans.naturality (α.toNatTrans.app x)).symm))
  pentagon := by
    intro _ _ _ _ _ F G H I
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change I.toFunctor.map (𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj x)))) ≫
      𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  triangle := by
    intro _ _ _ F G
    refine CartesianNatTrans.ext (NatTrans.ext (funext fun x ↦ ?_))
    change 𝟙 (G.toFunctor.obj (F.toFunctor.obj x)) ≫ 𝟙 _ =
      G.toFunctor.map (𝟙 (F.toFunctor.obj x))
    simp

/-- Proposition 2224: `LocallyCartesianCat.{v, u}` (`LCC`) is a strict 2-category. -/
instance instStrictBicategoryLocallyCartesianCat :
    Bicategory.Strict LocallyCartesianCat.{v, u} where
  id_comp F := CartesianFunctor.ext (F := 𝟙 _ ≫ F) (G := F) rfl
  comp_id F := CartesianFunctor.ext (F := F ≫ 𝟙 _) (G := F) rfl
  assoc F G H := CartesianFunctor.ext (F := (F ≫ G) ≫ H) (G := F ≫ G ≫ H) rfl
  leftUnitor_eqToIso F := by
    have hEq : 𝟙 _ ≫ F = F := CartesianFunctor.ext (F := 𝟙 _ ≫ F) (G := F) rfl
    refine Iso.ext (CartesianNatTrans.ext ?_)
    have heq : (eqToHom hEq : 𝟙 _ ≫ F ⟶ F).toNatTrans =
        (Functor.leftUnitor F.toFunctor).hom := by cases hEq; ext; rfl
    exact heq.symm
  rightUnitor_eqToIso F := by
    have hEq : F ≫ 𝟙 _ = F := CartesianFunctor.ext (F := F ≫ 𝟙 _) (G := F) rfl
    refine Iso.ext (CartesianNatTrans.ext ?_)
    have heq : (eqToHom hEq : F ≫ 𝟙 _ ⟶ F).toNatTrans =
        (Functor.rightUnitor F.toFunctor).hom := by cases hEq; ext; rfl
    exact heq.symm
  associator_eqToIso F G H := by
    have hEq : (F ≫ G) ≫ H = F ≫ G ≫ H :=
      CartesianFunctor.ext (F := (F ≫ G) ≫ H) (G := F ≫ G ≫ H) rfl
    refine Iso.ext (CartesianNatTrans.ext ?_)
    have heq : (eqToHom hEq : (F ≫ G) ≫ H ⟶ F ≫ G ≫ H).toNatTrans =
        (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom := by cases hEq; ext; rfl
    exact heq.symm

/-- Definition 2228 (`directories.tex` lines 2228–2230): a monad on `C` in `LCC` is equivalent to a
cartesian monad `(T : Monad C.carrier, IsCartesianMonad T)`. -/
def lccMonadEquivCartesianMonad (C : LocallyCartesianCat.{v, u}) :
    (Σ S : C ⟶ C, Bicategory.Monad S) ≃
      { T : CategoryTheory.Monad C.carrier // IsCartesianMonad T } where
  toFun m :=
    let _ : Bicategory.Monad m.1 := m.2
    ⟨{ toFunctor := m.1.toFunctor
       η := (Bicategory.Monad.eta (t := m.1)).toNatTrans
       μ := (Bicategory.Monad.mu (t := m.1)).toNatTrans
       assoc X := by
         have h := congrArg (fun α ↦ α.toNatTrans.app X) (Bicategory.Monad.mu_assoc m.1)
         change m.1.toFunctor.map ((Bicategory.Monad.mu (t := m.1)).toNatTrans.app X) ≫
             (Bicategory.Monad.mu (t := m.1)).toNatTrans.app X =
           𝟙 _ ≫ (Bicategory.Monad.mu (t := m.1)).toNatTrans.app (m.1.toFunctor.obj X) ≫
             (Bicategory.Monad.mu (t := m.1)).toNatTrans.app X at h
         rwa [Category.id_comp] at h
       left_unit X := congrArg (fun α ↦ α.toNatTrans.app X) (Bicategory.Monad.mu_eta m.1)
       right_unit X := congrArg (fun α ↦ α.toNatTrans.app X) (Bicategory.Monad.eta_mu m.1) },
     (isCartesianMonad_iff _).mpr
       ⟨m.1.preservesPullbacks, (Bicategory.Monad.eta (t := m.1)).isCartesian,
        (Bicategory.Monad.mu (t := m.1)).isCartesian⟩⟩
  invFun T :=
    let S : C ⟶ C := ⟨T.1.toFunctor, T.2.preservesPullbacks⟩
    ⟨S,
      { one := (⟨T.1.η, T.2.isCartesian_η⟩ : 𝟙 C ⟶ S)
        mul := (⟨T.1.μ, T.2.isCartesian_μ⟩ : S ≫ S ⟶ S)
        one_mul := CartesianNatTrans.ext (NatTrans.ext (funext fun X ↦ T.1.right_unit X))
        mul_one := CartesianNatTrans.ext (NatTrans.ext (funext fun X ↦ T.1.left_unit X))
        mul_assoc := CartesianNatTrans.ext (NatTrans.ext (funext fun X ↦ by
          change T.1.map (T.1.μ.app X) ≫ T.1.μ.app X =
            𝟙 _ ≫ T.1.μ.app (T.1.obj X) ≫ T.1.μ.app X
          rw [Category.id_comp]; exact T.1.assoc X)) }⟩
  left_inv := by rintro ⟨⟨F, _⟩, ⟨⟨η, _⟩, ⟨μ, _⟩, _, _, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨F, η, μ, _, _, _⟩, _⟩; rfl

end FormalMonadsAndLCC

/-! ### Part 3: Internal Categories, Span Promonads, Theorem 2172 & Corollary 2176 -/

section InternalCategoriesAndLifting

/-- Precomposing `InternalCategory.compGeneralized` with `k : W' ⟶ W`. -/
lemma compGeneralized_precomp {C : Type u} [Category.{v} C] (B : InternalCategory C)
    {W' W : C} (k : W' ⟶ W) (f g : W ⟶ B.mor) (hfg : f ≫ B.tgt = g ≫ B.src) :
    k ≫ B.compGeneralized f g hfg =
      B.compGeneralized (k ≫ f) (k ≫ g) (by rw [Category.assoc, hfg, Category.assoc]) := by
  rw [InternalCategory.compGeneralized_def, InternalCategory.compGeneralized_def, ← Category.assoc]
  congr 1
  exact B.isPullback.hom_ext (by simp) (by simp)

/-- Postcomposing `InternalCategory.compGeneralized` with `K.map` for an `InternalFunctor K`. -/
lemma map_compGeneralized {C : Type u} [Category.{v} C] {B D : InternalCategory C}
    (K : InternalFunctor B D) {W : C} (f g : W ⟶ B.mor) (hfg : f ≫ B.tgt = g ≫ B.src) :
    B.compGeneralized f g hfg ≫ K.map =
      D.compGeneralized (f ≫ K.map) (g ≫ K.map)
        (by rw [Category.assoc, K.map_tgt, ← Category.assoc, hfg,
          Category.assoc, ← K.map_src, ← Category.assoc]) := by
  rw [InternalCategory.compGeneralized_def, InternalCategory.compGeneralized_def,
    Category.assoc, K.compMor_map, ← Category.assoc]
  congr 1
  exact D.isPullback.hom_ext (by simp) (by simp)

/-- Pullback-extensionality helper for `InternalCategory.compGeneralized`: two generalized
composites in `B` are equal if they arise from equal left and right legs! -/
lemma compGeneralized_ext {C : Type u} [Category.{v} C] (B : InternalCategory C)
    {W : C} {f₁ f₂ g₁ g₂ : W ⟶ B.mor} {h₁ : f₁ ≫ B.tgt = g₁ ≫ B.src}
    {h₂ : f₂ ≫ B.tgt = g₂ ≫ B.src} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    B.compGeneralized f₁ g₁ h₁ = B.compGeneralized f₂ g₂ h₂ := by
  subst hf hg; rfl

/-- Internal natural transformation (2-cell in `Cat(C)`, `directories.tex` lines 2246–2266)
between internal functors `F, G : InternalFunctor E B`. -/
@[ext]
structure InternalNatTrans {C : Type u} [Category.{v} C]
    {E B : InternalCategory C} (F G : InternalFunctor E B) where
  /-- Component morphism `E.obj ⟶ B.mor`. -/
  app : E.obj ⟶ B.mor
  /-- Source of `app` is `F.obj`. -/
  app_src : app ≫ B.src = F.obj
  /-- Target of `app` is `G.obj`. -/
  app_tgt : app ≫ B.tgt = G.obj
  /-- Internal naturality square in `B`. -/
  naturality :
    B.compGeneralized (E.src ≫ app) G.map (by rw [Category.assoc, app_tgt, G.map_src]) =
      B.compGeneralized F.map (E.tgt ≫ app) (by rw [Category.assoc, app_src, F.map_tgt])

attribute [reassoc (attr := simp)] InternalNatTrans.app_src InternalNatTrans.app_tgt

/-- Identity internal natural transformation on `F : InternalFunctor E B`. -/
@[expose, simps]
noncomputable def InternalNatTrans.id {C : Type u} [Category.{v} C] {E B : InternalCategory C}
    (F : InternalFunctor E B) : InternalNatTrans F F where
  app := F.obj ≫ B.idMor
  app_src := by simp
  app_tgt := by simp
  naturality := by
    have h1 : B.compGeneralized (E.src ≫ F.obj ≫ B.idMor) F.map
        (by rw [Category.assoc, Category.assoc, B.id_tgt, Category.comp_id, F.map_src]) = F.map :=
      (compGeneralized_ext B (by rw [← Category.assoc, ← F.map_src, Category.assoc]) rfl).trans
        (B.id_compGeneralized F.map)
    have h2 : B.compGeneralized F.map (E.tgt ≫ F.obj ≫ B.idMor)
        (by rw [Category.assoc, Category.assoc, B.id_src, Category.comp_id, F.map_tgt]) = F.map :=
      (compGeneralized_ext B rfl (by rw [← Category.assoc, ← F.map_tgt, Category.assoc])).trans
        (B.compGeneralized_id F.map)
    exact (compGeneralized_ext B rfl rfl).trans
      (h1.trans (h2.symm.trans (compGeneralized_ext B rfl rfl)))

/-- Vertical composition of internal natural transformations. -/
@[expose, simps]
noncomputable def InternalNatTrans.vcomp {C : Type u} [Category.{v} C] {E B : InternalCategory C}
    {F G H : InternalFunctor E B} (α : InternalNatTrans F G) (β : InternalNatTrans G H) :
    InternalNatTrans F H where
  app := B.compGeneralized α.app β.app (by rw [α.app_tgt, β.app_src])
  app_src := by simp
  app_tgt := by simp
  naturality := by
    have hαβ : (E.src ≫ α.app) ≫ B.tgt = (E.src ≫ β.app) ≫ B.src := by
      rw [Category.assoc, α.app_tgt, Category.assoc, β.app_src]
    have hβH : (E.src ≫ β.app) ≫ B.tgt = H.map ≫ B.src := by
      rw [Category.assoc, β.app_tgt, H.map_src]
    have hGβ : G.map ≫ B.tgt = (E.tgt ≫ β.app) ≫ B.src := by
      rw [G.map_tgt, Category.assoc, β.app_src]
    have hFα : F.map ≫ B.tgt = (E.tgt ≫ α.app) ≫ B.src := by
      rw [F.map_tgt, Category.assoc, α.app_src]
    have hαβt : (E.tgt ≫ α.app) ≫ B.tgt = (E.tgt ≫ β.app) ≫ B.src := by
      rw [Category.assoc, α.app_tgt, Category.assoc, β.app_src]
    calc B.compGeneralized (E.src ≫ B.compGeneralized α.app β.app _) H.map _
      _ = B.compGeneralized (B.compGeneralized (E.src ≫ α.app) (E.src ≫ β.app) hαβ) H.map
            (by rw [B.compGeneralized_tgt, hβH]) :=
          compGeneralized_ext B (compGeneralized_precomp B E.src α.app β.app _) rfl
      _ = B.compGeneralized (E.src ≫ α.app) (B.compGeneralized (E.src ≫ β.app) H.map hβH)
            (by rw [B.compGeneralized_src, hαβ]) :=
          B.compGeneralized_assoc _ _ _ hαβ hβH
      _ = B.compGeneralized (E.src ≫ α.app) (B.compGeneralized G.map (E.tgt ≫ β.app) hGβ)
            (by rw [B.compGeneralized_src, Category.assoc, α.app_tgt, G.map_src]) :=
          compGeneralized_ext B rfl β.naturality
      _ = B.compGeneralized (B.compGeneralized (E.src ≫ α.app) G.map
            (by rw [Category.assoc, α.app_tgt, G.map_src])) (E.tgt ≫ β.app)
            (by rw [B.compGeneralized_tgt, hGβ]) :=
          (B.compGeneralized_assoc _ _ _ _ hGβ).symm
      _ = B.compGeneralized (B.compGeneralized F.map (E.tgt ≫ α.app) hFα) (E.tgt ≫ β.app)
            (by rw [B.compGeneralized_tgt, hαβt]) :=
          compGeneralized_ext B α.naturality rfl
      _ = B.compGeneralized F.map (B.compGeneralized (E.tgt ≫ α.app) (E.tgt ≫ β.app) hαβt)
            (by rw [B.compGeneralized_src, hFα]) :=
          B.compGeneralized_assoc _ _ _ hFα hαβt
      _ = B.compGeneralized F.map (E.tgt ≫ B.compGeneralized α.app β.app _) _ :=
          compGeneralized_ext B rfl (compGeneralized_precomp B E.tgt α.app β.app _).symm

/-- Left whiskering of an internal natural transformation by `K : InternalFunctor D E`. -/
@[expose, simps]
noncomputable def InternalNatTrans.whiskerLeft {C : Type u} [Category.{v} C]
    {D E B : InternalCategory C} (K : InternalFunctor D E) {F G : InternalFunctor E B}
    (α : InternalNatTrans F G) : InternalNatTrans (K.comp F) (K.comp G) where
  app := K.obj ≫ α.app
  app_src := by simp
  app_tgt := by simp
  naturality := by
    have hs : D.src ≫ K.obj ≫ α.app = K.map ≫ E.src ≫ α.app := by
      rw [← Category.assoc, ← K.map_src, Category.assoc]
    have ht : D.tgt ≫ K.obj ≫ α.app = K.map ≫ E.tgt ≫ α.app := by
      rw [← Category.assoc, ← K.map_tgt, Category.assoc]
    have hpre1 := compGeneralized_precomp B K.map (E.src ≫ α.app) G.map
      (by rw [Category.assoc, α.app_tgt, G.map_src])
    have hpre2 := compGeneralized_precomp B K.map F.map (E.tgt ≫ α.app)
      (by rw [F.map_tgt, Category.assoc, α.app_src])
    exact (compGeneralized_ext B hs rfl).trans
      (hpre1.symm.trans ((congrArg (K.map ≫ ·) α.naturality).trans
        (hpre2.trans (compGeneralized_ext B rfl ht.symm))))

/-- Right whiskering of an internal natural transformation by `L : InternalFunctor B D`. -/
@[expose, simps]
noncomputable def InternalNatTrans.whiskerRight {C : Type u} [Category.{v} C]
    {E B D : InternalCategory C} {F G : InternalFunctor E B} (α : InternalNatTrans F G)
    (L : InternalFunctor B D) : InternalNatTrans (F.comp L) (G.comp L) where
  app := α.app ≫ L.map
  app_src := by rw [Category.assoc, L.map_src, α.app_src_assoc]; rfl
  app_tgt := by rw [Category.assoc, L.map_tgt, α.app_tgt_assoc]; rfl
  naturality := by
    have h := congrArg (· ≫ L.map) α.naturality
    rw [map_compGeneralized, map_compGeneralized] at h
    exact (compGeneralized_ext D (Category.assoc _ _ _).symm rfl).trans
      (h.trans (compGeneralized_ext D rfl (Category.assoc _ _ _)))

/-- 1-morphism wrapper for the strict 2-category `InternalCategory C` (`Cat(C)`). -/
@[ext]
structure InternalFunctorHom {C : Type u} [Category.{v} C] (E B : InternalCategory C) where
  /-- Underlying `InternalFunctor E B`. -/
  toInternalFunctor : InternalFunctor E B

instance instQuiverInternalCategory (C : Type u) [Category.{v} C] :
    Quiver (InternalCategory C) where
  Hom E B := InternalFunctorHom E B

instance instQuiverInternalFunctorHom {C : Type u} [Category.{v} C] (E B : InternalCategory C) :
    Quiver (E ⟶ B) where
  Hom F G := InternalNatTrans F.1 G.1

noncomputable instance instCategoryInternalFunctorHom {C : Type u} [Category.{v} C]
    (E B : InternalCategory C) : Category (E ⟶ B) where
  id F := InternalNatTrans.id F.1
  comp α β := InternalNatTrans.vcomp α β
  id_comp {_ _} α := InternalNatTrans.ext <|
    (compGeneralized_ext B (by rw [InternalNatTrans.id_app, ← α.app_src, Category.assoc]) rfl).trans
      (B.id_compGeneralized α.app)
  comp_id {_ _} α := InternalNatTrans.ext <|
    (compGeneralized_ext B rfl (by rw [InternalNatTrans.id_app, ← α.app_tgt, Category.assoc])).trans
      (B.compGeneralized_id α.app)
  assoc α β γ := InternalNatTrans.ext <| B.compGeneralized_assoc α.app β.app γ.app _ _

/-- Explicit 2-isomorphism between equal 1-morphisms in `InternalCategory C`. -/
noncomputable def InternalNatTrans.idAppIso {C : Type u} [Category.{v} C]
    {E B : InternalCategory C} {F G : E ⟶ B} (hFG : F = G) : F ≅ G where
  hom :=
    { app := F.1.obj ≫ B.idMor
      app_src := by simp
      app_tgt := by cases hFG; simp
      naturality := by cases hFG; exact (InternalNatTrans.id F.1).naturality }
  inv :=
    { app := G.1.obj ≫ B.idMor
      app_src := by simp
      app_tgt := by cases hFG; simp
      naturality := by cases hFG; exact (InternalNatTrans.id F.1).naturality }
  hom_inv_id := by cases hFG; exact Category.id_comp (𝟙 F)
  inv_hom_id := by cases hFG; exact Category.id_comp (𝟙 F)

/-- Conjugate `u` on both sides (right-associated `s ≫ (u ≫ t)`) by source/target identity
morphisms in `B`. -/
lemma compGeneralized_id_conjR {C : Type u} [Category.{v} C] (B : InternalCategory C)
    {W : C} {u s t : W ⟶ B.mor} {ut : u ≫ B.tgt = t ≫ B.src}
    {sut : s ≫ B.tgt = B.compGeneralized u t ut ≫ B.src}
    (h_s : s = u ≫ B.src ≫ B.idMor) (h_t : t = u ≫ B.tgt ≫ B.idMor) :
    B.compGeneralized s (B.compGeneralized u t ut) sut = u := by
  have hut : B.compGeneralized u t ut = u :=
    (compGeneralized_ext B rfl h_t).trans (B.compGeneralized_id u)
  exact (compGeneralized_ext B h_s hut).trans (B.id_compGeneralized u)

/-- Strict 2-category (`Bicategory` + `Bicategory.Strict`) structure directly on
`InternalCategory C` (`Cat(C)`, `directories.tex` lines 2246–2266). -/
noncomputable instance instBicategoryInternalCategory (C : Type u) [Category.{v} C] :
    Bicategory (InternalCategory C) where
  id E := ⟨InternalFunctor.id E⟩
  comp F G := ⟨F.1.comp G.1⟩
  homCategory E B := instCategoryInternalFunctorHom E B
  whiskerLeft {_ _ _} K {_ _} α := InternalNatTrans.whiskerLeft K.1 α
  whiskerRight {_ _ _ _ _} α L := InternalNatTrans.whiskerRight α L.1
  associator F G H :=
    InternalNatTrans.idAppIso (InternalFunctorHom.ext (InternalFunctor.comp_assoc F.1 G.1 H.1))
  leftUnitor F := InternalNatTrans.idAppIso (InternalFunctorHom.ext (InternalFunctor.id_comp F.1))
  rightUnitor F := InternalNatTrans.idAppIso (InternalFunctorHom.ext (InternalFunctor.comp_id F.1))
  whiskerLeft_id {_ _ D} K F := InternalNatTrans.ext <| by
    change K.1.obj ≫ F.1.obj ≫ D.idMor = (K.1.obj ≫ F.1.obj) ≫ D.idMor
    rw [Category.assoc]
  whiskerLeft_comp := by
    intros _ _ _ K _ _ _ α β
    exact InternalNatTrans.ext (compGeneralized_precomp _ K.1.obj α.app β.app _)
  id_whiskerLeft {A B P Q} α := InternalNatTrans.ext <| by
    change 𝟙 A.obj ≫ α.app = B.compGeneralized ((𝟙 A.obj ≫ P.1.obj) ≫ B.idMor)
      (B.compGeneralized α.app (Q.1.obj ≫ B.idMor) _) _
    rw [Category.id_comp]
    exact (compGeneralized_id_conjR B
      (by rw [Category.id_comp, ← α.app_src, Category.assoc])
      (by rw [← α.app_tgt, Category.assoc])).symm
  comp_whiskerLeft {_ _ _ D} F G {P Q} α := InternalNatTrans.ext <| by
    change (F.1.obj ≫ G.1.obj) ≫ α.app =
      D.compGeneralized (((F.1.obj ≫ G.1.obj) ≫ P.1.obj) ≫ D.idMor)
        (D.compGeneralized (F.1.obj ≫ G.1.obj ≫ α.app)
          ((F.1.obj ≫ G.1.obj ≫ Q.1.obj) ≫ D.idMor) _) _
    rw [Category.assoc]
    exact (compGeneralized_id_conjR D
      (by simp only [Category.assoc, ← α.app_src])
      (by simp only [Category.assoc, ← α.app_tgt])).symm
  id_whiskerRight {_ B D} F L := InternalNatTrans.ext <| by
    change (F.1.obj ≫ B.idMor) ≫ L.1.map = (F.1.obj ≫ L.1.obj) ≫ D.idMor
    rw [Category.assoc, L.1.idMor_map, Category.assoc]
  comp_whiskerRight := by
    intros _ _ _ _ _ _ α β L; exact InternalNatTrans.ext (map_compGeneralized L.1 α.app β.app _)
  whiskerRight_id {_ B P Q} α := InternalNatTrans.ext <| by
    change α.app ≫ 𝟙 B.mor = B.compGeneralized ((P.1.obj ≫ 𝟙 B.obj) ≫ B.idMor)
      (B.compGeneralized α.app (Q.1.obj ≫ B.idMor) _) _
    rw [Category.comp_id]
    exact (compGeneralized_id_conjR B
      (by rw [Category.comp_id, ← α.app_src, Category.assoc])
      (by rw [← α.app_tgt, Category.assoc])).symm
  whiskerRight_comp {_ _ _ D P Q} α G H := InternalNatTrans.ext <| by
    change α.app ≫ G.1.map ≫ H.1.map =
      D.compGeneralized ((P.1.obj ≫ G.1.obj ≫ H.1.obj) ≫ D.idMor)
        (D.compGeneralized ((α.app ≫ G.1.map) ≫ H.1.map)
          (((Q.1.obj ≫ G.1.obj) ≫ H.1.obj) ≫ D.idMor) _) _
    rw [← Category.assoc α.app]
    exact (compGeneralized_id_conjR D
      (by simp only [Category.assoc, H.1.map_src_assoc, G.1.map_src_assoc, α.app_src_assoc])
      (by simp only [Category.assoc, H.1.map_tgt_assoc, G.1.map_tgt_assoc, α.app_tgt_assoc])).symm
  whisker_assoc {_ _ _ D} F {P Q} α H := InternalNatTrans.ext <| by
    change (F.1.obj ≫ α.app) ≫ H.1.map =
      D.compGeneralized (((F.1.obj ≫ P.1.obj) ≫ H.1.obj) ≫ D.idMor)
        (D.compGeneralized (F.1.obj ≫ α.app ≫ H.1.map)
          ((F.1.obj ≫ Q.1.obj ≫ H.1.obj) ≫ D.idMor) _) _
    rw [Category.assoc]
    exact (compGeneralized_id_conjR D
      (by simp only [Category.assoc, H.1.map_src_assoc, α.app_src_assoc])
      (by simp only [Category.assoc, H.1.map_tgt_assoc, α.app_tgt_assoc])).symm
  whisker_exchange {_ E B P₁ P₂ Q₁ Q₂} α β := InternalNatTrans.ext <| by
    change B.compGeneralized (P₁.1.obj ≫ β.app) (α.app ≫ Q₂.1.map) _ =
      B.compGeneralized (α.app ≫ Q₁.1.map) (P₂.1.obj ≫ β.app) _
    have h := congrArg (α.app ≫ ·) β.naturality
    rw [compGeneralized_precomp, compGeneralized_precomp] at h
    have hs : α.app ≫ E.src ≫ β.app = P₁.1.obj ≫ β.app := by rw [← Category.assoc, α.app_src]
    have ht : α.app ≫ E.tgt ≫ β.app = P₂.1.obj ≫ β.app := by rw [← Category.assoc, α.app_tgt]
    exact (compGeneralized_ext B hs.symm rfl).trans (h.trans (compGeneralized_ext B rfl ht))
  pentagon {_ _ _ D E} F G H I := InternalNatTrans.ext <| by
    let u : _ ⟶ E.mor := (F.1.obj ≫ (G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor
    have hR : (((F.1.obj ≫ G.1.obj) ≫ H.1.obj) ≫ D.idMor) ≫ I.1.map = u ≫ E.src ≫ E.idMor := by
      simp [u, Category.assoc]
    have hM : ((F.1.obj ≫ G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor = u := by simp [u]
    have hL : F.1.obj ≫ ((G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor = u ≫ E.tgt ≫ E.idMor := by
      simp [u]
    have hRHS1 : (((F.1.obj ≫ G.1.obj) ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor = u ≫ E.src ≫ E.idMor := by
      simp [u]
    have hRHS2 : ((F.1.obj ≫ G.1.obj) ≫ H.1.obj ≫ I.1.obj) ≫ E.idMor = u := by simp [u]
    have hm_eq : E.compGeneralized (((F.1.obj ≫ G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor)
        (F.1.obj ≫ ((G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor)
        (by simp) = u :=
      (compGeneralized_ext E (h₂ := by simp) hM hL).trans (E.compGeneralized_id u)
    have hlhs : E.compGeneralized ((((F.1.obj ≫ G.1.obj) ≫ H.1.obj) ≫ D.idMor) ≫ I.1.map)
        (E.compGeneralized (((F.1.obj ≫ G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor)
          (F.1.obj ≫ ((G.1.obj ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor) (by simp))
        (by simp [Category.assoc]) = u :=
      (compGeneralized_ext E (h₂ := by simp) hR hm_eq).trans (E.id_compGeneralized u)
    have hrhs : E.compGeneralized ((((F.1.obj ≫ G.1.obj) ≫ H.1.obj) ≫ I.1.obj) ≫ E.idMor)
        (((F.1.obj ≫ G.1.obj) ≫ H.1.obj ≫ I.1.obj) ≫ E.idMor) (by simp) = u :=
      (compGeneralized_ext E (h₂ := by simp) hRHS1 hRHS2).trans (E.id_compGeneralized u)
    exact (compGeneralized_ext E rfl (compGeneralized_ext E rfl rfl)).trans
      (hlhs.trans (hrhs.symm.trans (compGeneralized_ext E rfl rfl)))
  triangle {_ B D} F G := InternalNatTrans.ext <| by
    change D.compGeneralized (((F.1.obj ≫ 𝟙 B.obj) ≫ G.1.obj) ≫ D.idMor)
        (F.1.obj ≫ (𝟙 B.obj ≫ G.1.obj) ≫ D.idMor) _ =
      ((F.1.obj ≫ 𝟙 B.obj) ≫ B.idMor) ≫ G.1.map
    let u : _ ⟶ D.mor := (F.1.obj ≫ G.1.obj) ≫ D.idMor
    have h1 : ((F.1.obj ≫ 𝟙 B.obj) ≫ G.1.obj) ≫ D.idMor = u ≫ D.src ≫ D.idMor := by simp [u]
    have h2 : F.1.obj ≫ (𝟙 B.obj ≫ G.1.obj) ≫ D.idMor = u := by simp [u]
    have h3 : ((F.1.obj ≫ 𝟙 B.obj) ≫ B.idMor) ≫ G.1.map = u := by simp [u, Category.assoc]
    exact ((compGeneralized_ext D h1 h2).trans (D.id_compGeneralized u)).trans h3.symm

lemma InternalNatTrans.hom_eqToHom_app {C : Type u} [Category.{v} C]
    {E B : InternalCategory C} {F G : E ⟶ B} (hFG : F = G) :
    (eqToHom hFG : F ⟶ G).app = F.1.obj ≫ B.idMor := by
  subst hFG; rfl

/-- `InternalCategory C` (`Cat(C)`) is a strict bicategory (`Bicategory.Strict`). -/
noncomputable instance instStrictBicategoryInternalCategory (C : Type u) [Category.{v} C] :
    Bicategory.Strict (InternalCategory C) where
  id_comp F := InternalFunctorHom.ext (InternalFunctor.id_comp F.1)
  comp_id F := InternalFunctorHom.ext (InternalFunctor.comp_id F.1)
  assoc F G H := InternalFunctorHom.ext (InternalFunctor.comp_assoc F.1 G.1 H.1)
  leftUnitor_eqToIso F := by
    refine Iso.ext (InternalNatTrans.ext ?_)
    rw [eqToIso.hom, InternalNatTrans.hom_eqToHom_app]; rfl
  rightUnitor_eqToIso F := by
    refine Iso.ext (InternalNatTrans.ext ?_)
    rw [eqToIso.hom, InternalNatTrans.hom_eqToHom_app]; rfl
  associator_eqToIso F G H := by
    refine Iso.ext (InternalNatTrans.ext ?_)
    rw [eqToIso.hom, InternalNatTrans.hom_eqToHom_app]; rfl

/-- Span promonad in `C` (`directories.tex` lines 2267–2295): a span `X₀ ← X₁ → X₀` together with a
pullback `X₁ ×_{X₀} X₁` of composable pairs and span morphisms for unit `X₀ → X₁` and composition
`X₁ ×_{X₀} X₁ → X₁` satisfying left/right unitality and generalized associativity. -/
structure SpanPromonad (C : Type u) [Category.{v} C] where
  /-- Vertex object `X₀` of the span. -/
  vertex : C
  /-- Apex object `X₁` of the span `X₀ ← X₁ → X₀`. -/
  apex : C
  /-- Left leg `s : X₁ ⟶ X₀` of the span. -/
  leftLeg : apex ⟶ vertex
  /-- Right leg `t : X₁ ⟶ X₀` of the span. -/
  rightLeg : apex ⟶ vertex
  /-- Chosen pullback apex `X₁ ×_{X₀} X₁` for horizontal span composition. -/
  compApex : C
  /-- First projection `π₁ : X₁ ×_{X₀} X₁ ⟶ X₁`. -/
  fst : compApex ⟶ apex
  /-- Second projection `π₂ : X₁ ×_{X₀} X₁ ⟶ X₁`. -/
  snd : compApex ⟶ apex
  /-- Pullback witness for `compApex`. -/
  isPullback : IsPullback fst snd rightLeg leftLeg
  /-- Unit span morphism `η : X₀ ⟶ X₁`. -/
  unit : vertex ⟶ apex
  /-- Left span-leg preservation for `unit`. -/
  unit_left : unit ≫ leftLeg = 𝟙 vertex
  /-- Right span-leg preservation for `unit`. -/
  unit_right : unit ≫ rightLeg = 𝟙 vertex
  /-- Multiplication span morphism `μ : X₁ ×_{X₀} X₁ ⟶ X₁`. -/
  mul : compApex ⟶ apex
  /-- Left span-leg preservation for `mul`. -/
  mul_left : mul ≫ leftLeg = fst ≫ leftLeg
  /-- Right span-leg preservation for `mul`. -/
  mul_right : mul ≫ rightLeg = snd ≫ rightLeg
  /-- Left unitality of the span promonad. -/
  left_unit :
    isPullback.lift (leftLeg ≫ unit) (𝟙 apex)
      (by rw [Category.assoc, unit_right, Category.comp_id, Category.id_comp]) ≫ mul = 𝟙 apex
  /-- Right unitality of the span promonad. -/
  right_unit :
    isPullback.lift (𝟙 apex) (rightLeg ≫ unit)
      (by rw [Category.id_comp, Category.assoc, unit_left, Category.comp_id]) ≫ mul = 𝟙 apex
  /-- Associativity of the span promonad on generalized composable triples. -/
  mul_assoc :
    ∀ ⦃W : C⦄ (f g h : W ⟶ apex) (hfg : f ≫ rightLeg = g ≫ leftLeg)
      (hgh : g ≫ rightLeg = h ≫ leftLeg),
      isPullback.lift (isPullback.lift f g hfg ≫ mul) h
        (by rw [Category.assoc, mul_right, ← Category.assoc, isPullback.lift_snd, hgh]) ≫ mul =
      isPullback.lift f (isPullback.lift g h hgh ≫ mul)
        (by rw [Category.assoc, mul_left, ← Category.assoc, isPullback.lift_fst, hfg]) ≫ mul

/-- Equivalence between span promonads in `Span(C)` and internal categories in `C`
(`directories.tex` lines 2267–2295). -/
def spanPromonadEquivInternalCategory (C : Type u) [Category.{v} C] :
    SpanPromonad C ≃ InternalCategory C where
  toFun P :=
    { obj := P.vertex, mor := P.apex, compDom := P.compApex, src := P.leftLeg, tgt := P.rightLeg,
      idMor := P.unit, fst := P.fst, snd := P.snd, isPullback := P.isPullback, compMor := P.mul,
      id_src := P.unit_left, id_tgt := P.unit_right, comp_src := P.mul_left,
      comp_tgt := P.mul_right, id_comp_mor := P.left_unit, comp_id_mor := P.right_unit,
      assoc_mor := P.mul_assoc }
  invFun E :=
    { vertex := E.obj, apex := E.mor, leftLeg := E.src, rightLeg := E.tgt, compApex := E.compDom,
      fst := E.fst, snd := E.snd, isPullback := E.isPullback, unit := E.idMor,
      unit_left := E.id_src, unit_right := E.id_tgt, mul := E.compMor, mul_left := E.comp_src,
      mul_right := E.comp_tgt, left_unit := E.id_comp_mor, right_unit := E.comp_id_mor,
      mul_assoc := E.assoc_mor }
  left_inv := by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl

/-- Action of a pullback-preserving functor `F : C ⥤ D` on an internal category `E` in a locally
cartesian category `[HasPullbacks C]` (`directories.tex` Theorem 2172, lines 2172–2174), sending
underlying spans `E.obj ← E.mor → E.obj` to `F.obj E.obj ← F.obj E.mor → F.obj E.obj`. -/
@[expose, simps]
noncomputable def mapInternalCategory {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    (E : InternalCategory C) : InternalCategory D where
  obj := F.obj E.obj
  mor := F.obj E.mor
  compDom := F.obj E.compDom
  src := F.map E.src
  tgt := F.map E.tgt
  idMor := F.map E.idMor
  fst := F.map E.fst
  snd := F.map E.snd
  isPullback := E.isPullback.map F
  compMor := F.map E.compMor
  id_src := by rw [← F.map_comp, E.id_src, F.map_id]
  id_tgt := by rw [← F.map_comp, E.id_tgt, F.map_id]
  comp_src := by rw [← F.map_comp, ← F.map_comp, E.comp_src]
  comp_tgt := by rw [← F.map_comp, ← F.map_comp, E.comp_tgt]
  id_comp_mor := by
    have hpb := E.isPullback.map F
    have hw1 : (F.map E.src ≫ F.map E.idMor) ≫ F.map E.tgt = 𝟙 (F.obj E.mor) ≫ F.map E.src := by
      rw [← F.map_comp, ← F.map_comp, Category.assoc, E.id_tgt, Category.comp_id, Category.id_comp]
    have hl : hpb.lift (F.map E.src ≫ F.map E.idMor) (𝟙 (F.obj E.mor)) hw1 =
        F.map (E.isPullback.lift (E.src ≫ E.idMor) (𝟙 E.mor) (by simp)) :=
      hpb.hom_ext
        (by rw [IsPullback.lift_fst, (F.map_comp _ E.fst).symm, E.isPullback.lift_fst, F.map_comp])
        (by rw [IsPullback.lift_snd, (F.map_comp _ E.snd).symm, E.isPullback.lift_snd, F.map_id])
    rw [hl, ← F.map_comp, E.id_comp_mor, F.map_id]
  comp_id_mor := by
    have hpb := E.isPullback.map F
    have hw2 : 𝟙 (F.obj E.mor) ≫ F.map E.tgt = (F.map E.tgt ≫ F.map E.idMor) ≫ F.map E.src := by
      rw [Category.id_comp, ← F.map_comp, ← F.map_comp, Category.assoc, E.id_src, Category.comp_id]
    have hl : hpb.lift (𝟙 (F.obj E.mor)) (F.map E.tgt ≫ F.map E.idMor) hw2 =
        F.map (E.isPullback.lift (𝟙 E.mor) (E.tgt ≫ E.idMor) (by simp)) :=
      hpb.hom_ext
        (by rw [IsPullback.lift_fst, (F.map_comp _ E.fst).symm, E.isPullback.lift_fst, F.map_id])
        (by rw [IsPullback.lift_snd, (F.map_comp _ E.snd).symm, E.isPullback.lift_snd, F.map_comp])
    rw [hl, ← F.map_comp, E.comp_id_mor, F.map_id]
  assoc_mor {W} f g h hfg hgh := by
    let pb := E.isPullback.map F
    let p₁₂ : Limits.pullback E.snd E.fst ⟶ E.compDom := Limits.pullback.fst E.snd E.fst
    let p₂₃ : Limits.pullback E.snd E.fst ⟶ E.compDom := Limits.pullback.snd E.snd E.fst
    have hp_cond : p₁₂ ≫ E.snd = p₂₃ ≫ E.fst := Limits.pullback.condition
    let pb₃ : IsPullback (F.map p₁₂) (F.map p₂₃) (F.map E.snd) (F.map E.fst) :=
      (IsPullback.of_hasPullback E.snd E.fst).map F
    let u₁₂ := pb.lift f g hfg
    let u₂₃ := pb.lift g h hgh
    have hu : u₁₂ ≫ F.map E.snd = u₂₃ ≫ F.map E.fst := by rw [pb.lift_snd, pb.lift_fst]
    let u := pb₃.lift u₁₂ u₂₃ hu
    have hf_eq : f = u ≫ F.map (p₁₂ ≫ E.fst) := by
      rw [F.map_comp, ← Category.assoc, pb₃.lift_fst, pb.lift_fst]
    have hh_eq : h = u ≫ F.map (p₂₃ ≫ E.snd) := by
      rw [F.map_comp, ← Category.assoc, pb₃.lift_snd, pb.lift_snd]
    have h12_w : (p₁₂ ≫ E.fst) ≫ E.tgt = (p₁₂ ≫ E.snd) ≫ E.src := by
      rw [Category.assoc, E.isPullback.w, ← Category.assoc]
    have h12_eq : E.isPullback.lift (p₁₂ ≫ E.fst) (p₁₂ ≫ E.snd) h12_w = p₁₂ :=
      E.isPullback.hom_ext (by simp) (by simp)
    have h23_w : (p₁₂ ≫ E.snd) ≫ E.tgt = (p₂₃ ≫ E.snd) ≫ E.src := by
      rw [hp_cond, Category.assoc, E.isPullback.w, ← Category.assoc]
    have h23_eq : E.isPullback.lift (p₁₂ ≫ E.snd) (p₂₃ ≫ E.snd) h23_w = p₂₃ :=
      E.isPullback.hom_ext (by simp [hp_cond]) (by simp)
    have hLw0 : (p₁₂ ≫ E.compMor) ≫ E.tgt = (p₂₃ ≫ E.snd) ≫ E.src := by
      rw [Category.assoc, E.comp_tgt, ← Category.assoc, hp_cond, Category.assoc, E.isPullback.w,
        ← Category.assoc]
    have hLw1 : (E.isPullback.lift (p₁₂ ≫ E.fst) (p₁₂ ≫ E.snd) h12_w ≫ E.compMor) ≫ E.tgt =
        (p₂₃ ≫ E.snd) ≫ E.src := by rw [h12_eq]; exact hLw0
    have hLw : (u₁₂ ≫ F.map E.compMor) ≫ F.map E.tgt = h ≫ F.map E.src := by
      rw [Category.assoc, ← F.map_comp, E.comp_tgt, F.map_comp, ← Category.assoc, pb.lift_snd, hgh]
    have hL : pb.lift (u₁₂ ≫ F.map E.compMor) h hLw =
        u ≫ F.map (E.isPullback.lift
          (E.isPullback.lift (p₁₂ ≫ E.fst) (p₁₂ ≫ E.snd) h12_w ≫ E.compMor)
          (p₂₃ ≫ E.snd) hLw1) := by
      refine pb.hom_ext ?_ ?_
      · rw [pb.lift_fst, Category.assoc, ← F.map_comp, E.isPullback.lift_fst, h12_eq,
          F.map_comp, ← Category.assoc, pb₃.lift_fst]
      · rw [pb.lift_snd, Category.assoc, ← F.map_comp, E.isPullback.lift_snd, hh_eq]
    have hRw0 : (p₁₂ ≫ E.fst) ≫ E.tgt = (p₂₃ ≫ E.compMor) ≫ E.src := by
      rw [Category.assoc, E.isPullback.w, ← Category.assoc, hp_cond, Category.assoc p₂₃,
        ← E.comp_src, ← Category.assoc]
    have hRw1 : (p₁₂ ≫ E.fst) ≫ E.tgt =
        (E.isPullback.lift (p₁₂ ≫ E.snd) (p₂₃ ≫ E.snd) h23_w ≫ E.compMor) ≫ E.src := by
      rw [h23_eq]; exact hRw0
    have hRw : f ≫ F.map E.tgt = (u₂₃ ≫ F.map E.compMor) ≫ F.map E.src := by
      rw [Category.assoc, ← F.map_comp, E.comp_src, F.map_comp, ← Category.assoc, pb.lift_fst, hfg]
    have hR : pb.lift f (u₂₃ ≫ F.map E.compMor) hRw =
        u ≫ F.map (E.isPullback.lift (p₁₂ ≫ E.fst)
          (E.isPullback.lift (p₁₂ ≫ E.snd) (p₂₃ ≫ E.snd) h23_w ≫ E.compMor) hRw1) := by
      refine pb.hom_ext ?_ ?_
      · rw [pb.lift_fst, Category.assoc, ← F.map_comp, E.isPullback.lift_fst, hf_eq]
      · rw [pb.lift_snd, Category.assoc, ← F.map_comp, E.isPullback.lift_snd, h23_eq,
          F.map_comp, ← Category.assoc, pb₃.lift_snd]
    rw [hL, hR, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, E.assoc_mor]

/-- `F.map` commutes with `InternalCategory.compGeneralized` for pullback-preserving `F`. -/
lemma mapInternalCategory_compGeneralized {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    (E : InternalCategory C) {W : C} (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    F.map (E.compGeneralized f g hfg) =
      (mapInternalCategory F E).compGeneralized (F.map f) (F.map g)
        (by
          change F.map f ≫ F.map E.tgt = F.map g ≫ F.map E.src
          rw [← F.map_comp, ← F.map_comp, hfg]) := by
  have hcomp : F.map f ≫ F.map E.tgt = F.map g ≫ F.map E.src := by
    rw [← F.map_comp, ← F.map_comp, hfg]
  change F.map (E.isPullback.lift f g hfg ≫ E.compMor) =
    (E.isPullback.map F).lift (F.map f) (F.map g) hcomp ≫ F.map E.compMor
  rw [F.map_comp]
  congr 1
  exact (E.isPullback.map F).hom_ext
    (by
      have h1 : (E.isPullback.map F).lift (F.map f) (F.map g) hcomp ≫ F.map E.fst = F.map f :=
        IsPullback.lift_fst _ _ _ _
      rw [h1, ← F.map_comp, E.isPullback.lift_fst])
    (by
      have h2 : (E.isPullback.map F).lift (F.map f) (F.map g) hcomp ≫ F.map E.snd = F.map g :=
        IsPullback.lift_snd _ _ _ _
      rw [h2, ← F.map_comp, E.isPullback.lift_snd])

/-- Action of a pullback-preserving functor `F : C ⥤ D` on an `InternalFunctor`. -/
@[expose, simps!]
noncomputable def mapInternalFunctor {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {E B : InternalCategory C} (p : InternalFunctor E B) :
    InternalFunctor (mapInternalCategory F E) (mapInternalCategory F B) where
  obj := F.map p.obj
  map := F.map p.map
  map_src := by
    change F.map p.map ≫ F.map B.src = F.map E.src ≫ F.map p.obj
    rw [← F.map_comp, ← F.map_comp, p.map_src]
  map_tgt := by
    change F.map p.map ≫ F.map B.tgt = F.map E.tgt ≫ F.map p.obj
    rw [← F.map_comp, ← F.map_comp, p.map_tgt]
  idMor_map := by
    change F.map E.idMor ≫ F.map p.map = F.map p.obj ≫ F.map B.idMor
    rw [← F.map_comp, ← F.map_comp, p.idMor_map]
  compMor_map := by
    have hcomp : (F.map E.fst ≫ F.map p.map) ≫ F.map B.tgt =
        (F.map E.snd ≫ F.map p.map) ≫ F.map B.src := by
      rw [Category.assoc, ← F.map_comp, p.map_tgt, F.map_comp, ← Category.assoc,
        ← F.map_comp, E.isPullback.w, F.map_comp, Category.assoc, ← F.map_comp, ← p.map_src,
        F.map_comp, ← Category.assoc]
    change F.map E.compMor ≫ F.map p.map =
      (B.isPullback.map F).lift (F.map E.fst ≫ F.map p.map) (F.map E.snd ≫ F.map p.map) hcomp ≫
        F.map B.compMor
    rw [← F.map_comp, p.compMor_map, F.map_comp]
    congr 1
    exact (B.isPullback.map F).hom_ext
      (by
        have h1 : (B.isPullback.map F).lift (F.map E.fst ≫ F.map p.map)
            (F.map E.snd ≫ F.map p.map) hcomp ≫ F.map B.fst = F.map E.fst ≫ F.map p.map :=
          IsPullback.lift_fst _ _ _ _
        rw [h1, ← F.map_comp, B.isPullback.lift_fst, F.map_comp])
      (by
        have h2 : (B.isPullback.map F).lift (F.map E.fst ≫ F.map p.map)
            (F.map E.snd ≫ F.map p.map) hcomp ≫ F.map B.snd = F.map E.snd ≫ F.map p.map :=
          IsPullback.lift_snd _ _ _ _
        rw [h2, ← F.map_comp, B.isPullback.lift_snd, F.map_comp])

/-- Action of a pullback-preserving functor `F : C ⥤ D` on an `InternalNatTrans`. -/
@[expose, simps!]
noncomputable def mapInternalNatTrans {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]
    {E B : InternalCategory C} {p q : InternalFunctor E B} (α : InternalNatTrans p q) :
    InternalNatTrans (mapInternalFunctor F p) (mapInternalFunctor F q) where
  app := F.map α.app
  app_src := by change F.map α.app ≫ F.map B.src = F.map p.obj; rw [← F.map_comp, α.app_src]
  app_tgt := by change F.map α.app ≫ F.map B.tgt = F.map q.obj; rw [← F.map_comp, α.app_tgt]
  naturality := by
    have h := congrArg F.map α.naturality
    rw [mapInternalCategory_compGeneralized, mapInternalCategory_compGeneralized] at h
    exact (compGeneralized_ext (mapInternalCategory F B) (F.map_comp _ _).symm rfl).trans
      (h.trans (compGeneralized_ext (mapInternalCategory F B) rfl (F.map_comp _ _)))

/-- Small-category structure on `E.obj` realized from any `E : InternalCategory (Type u)`, with
morphisms `A ⟶ B` given by `{ m : E.mor // E.src m = A ∧ E.tgt m = B }`. -/
abbrev internalCatToSmallCatObj (E : InternalCategory (Type u)) : Type u := E.obj

noncomputable instance instSmallCategoryInternalCatToSmallCatObj (E : InternalCategory (Type u)) :
    SmallCategory (internalCatToSmallCatObj E) where
  Hom A B := { m : E.mor // E.src m = A ∧ E.tgt m = B }
  id A := ⟨E.idMor A, congr_hom E.id_src A, congr_hom E.id_tgt A⟩
  comp {A B D} f g :=
    ⟨E.compGeneralized (↾fun _ : PUnit.{u + 1} ↦ f.1) (↾fun _ ↦ g.1)
        (by ext ⟨⟩; exact f.2.2.trans g.2.1.symm) PUnit.unit,
      (congr_hom (E.compGeneralized_src _ _ _) PUnit.unit).trans f.2.1,
      (congr_hom (E.compGeneralized_tgt _ _ _) PUnit.unit).trans g.2.2⟩
  id_comp {A B} f := Subtype.ext <| by
    have h1 : (↾fun _ : PUnit.{u + 1} ↦ E.idMor A) =
        (↾fun _ : PUnit.{u + 1} ↦ f.1) ≫ E.src ≫ E.idMor := by
      ext ⟨⟩; exact congrArg E.idMor f.2.1.symm
    exact congr_hom ((compGeneralized_ext E h1 rfl).trans (E.id_compGeneralized _)) PUnit.unit
  comp_id {A B} f := Subtype.ext <| by
    have h2 : (↾fun _ : PUnit.{u + 1} ↦ E.idMor B) =
        (↾fun _ : PUnit.{u + 1} ↦ f.1) ≫ E.tgt ≫ E.idMor := by
      ext ⟨⟩; exact congrArg E.idMor f.2.2.symm
    exact congr_hom ((compGeneralized_ext E rfl h2).trans (E.compGeneralized_id _)) PUnit.unit
  assoc {A B D G} f g h := Subtype.ext <| by
    let uf : PUnit.{u + 1} ⟶ E.mor := ↾fun _ ↦ f.1
    let ug : PUnit.{u + 1} ⟶ E.mor := ↾fun _ ↦ g.1
    let uh : PUnit.{u + 1} ⟶ E.mor := ↾fun _ ↦ h.1
    have hfg : uf ≫ E.tgt = ug ≫ E.src := by ext ⟨⟩; exact f.2.2.trans g.2.1.symm
    have hgh : ug ≫ E.tgt = uh ≫ E.src := by ext ⟨⟩; exact g.2.2.trans h.2.1.symm
    have hl : (↾fun _ : PUnit.{u + 1} ↦ E.compGeneralized uf ug hfg PUnit.unit) =
        E.compGeneralized uf ug hfg := by ext ⟨⟩; rfl
    have hr : (↾fun _ : PUnit.{u + 1} ↦ E.compGeneralized ug uh hgh PUnit.unit) =
        E.compGeneralized ug uh hgh := by ext ⟨⟩; rfl
    exact congr_hom ((compGeneralized_ext E hl rfl).trans
      ((E.compGeneralized_assoc uf ug uh hfg hgh).trans
        (compGeneralized_ext E rfl hr.symm))) PUnit.unit

/-- Realization of an `InternalFunctor` in `Type u` as an ordinary `Functor`. -/
@[expose]
noncomputable def internalFunctorToFunctor {E B : InternalCategory (Type u)}
    (p : InternalFunctor E B) :
    internalCatToSmallCatObj E ⥤ internalCatToSmallCatObj B where
  obj x := p.obj x
  map {x y} f :=
    ⟨p.map f.1,
      (congr_hom p.map_src f.1).trans (congrArg p.obj f.2.1),
      (congr_hom p.map_tgt f.1).trans (congrArg p.obj f.2.2)⟩
  map_id x := Subtype.ext (congr_hom p.idMor_map x)
  map_comp {x y z} f g := Subtype.ext <| by
    exact congr_hom (map_compGeneralized p (↾fun _ : PUnit.{u + 1} ↦ f.1)
      (↾fun _ ↦ g.1) (by ext ⟨⟩; exact f.2.2.trans g.2.1.symm)) PUnit.unit

/-- Realization of an `InternalNatTrans` in `Type u` as an ordinary `NatTrans`. -/
@[expose]
noncomputable def internalNatTransToNatTrans {E B : InternalCategory (Type u)}
    {p q : InternalFunctor E B} (α : InternalNatTrans p q) :
    internalFunctorToFunctor p ⟶ internalFunctorToFunctor q where
  app x := ⟨α.app x, congr_hom α.app_src x, congr_hom α.app_tgt x⟩
  naturality {x y} f := Subtype.ext <| by
    let uf : PUnit.{u + 1} ⟶ E.mor := ↾fun _ ↦ f.1
    have h := congrArg (uf ≫ ·) α.naturality
    rw [compGeneralized_precomp, compGeneralized_precomp] at h
    have hs : uf ≫ E.src ≫ α.app = ↾fun _ ↦ α.app x := by ext ⟨⟩; exact congrArg α.app f.2.1
    have ht : uf ≫ E.tgt ≫ α.app = ↾fun _ ↦ α.app y := by ext ⟨⟩; exact congrArg α.app f.2.2
    have hm1 : uf ≫ p.map = ↾fun _ ↦ p.map f.1 := by ext ⟨⟩; rfl
    have hm2 : uf ≫ q.map = ↾fun _ ↦ q.map f.1 := by ext ⟨⟩; rfl
    have hLsq : (↾fun _ : PUnit.{u + 1} ↦ p.map f.1) ≫ B.tgt =
        (↾fun _ : PUnit.{u + 1} ↦ α.app y) ≫ B.src := by
      ext ⟨⟩
      exact ((congr_hom p.map_tgt f.1).trans (congrArg p.obj f.2.2)).trans
        (congr_hom α.app_src y).symm
    have hRsq : (↾fun _ : PUnit.{u + 1} ↦ α.app x) ≫ B.tgt =
        (↾fun _ : PUnit.{u + 1} ↦ q.map f.1) ≫ B.src := by
      ext ⟨⟩
      exact (congr_hom α.app_tgt x).trans
        ((congr_hom q.map_src f.1).trans (congrArg q.obj f.2.1)).symm
    have hL₀ : (uf ≫ p.map) ≫ B.tgt = (uf ≫ E.tgt ≫ α.app) ≫ B.src := by
      rw [Category.assoc, p.map_tgt, Category.assoc, Category.assoc, α.app_src, ← Category.assoc]
    have hR₀ : (uf ≫ E.src ≫ α.app) ≫ B.tgt = (uf ≫ q.map) ≫ B.src := by
      rw [Category.assoc, Category.assoc, α.app_tgt, Category.assoc, q.map_src, ← Category.assoc]
    have hL : B.compGeneralized (uf ≫ p.map) (uf ≫ E.tgt ≫ α.app) hL₀ =
        B.compGeneralized (↾fun _ : PUnit.{u + 1} ↦ p.map f.1) (↾fun _ ↦ α.app y) hLsq :=
      compGeneralized_ext B hm1 ht
    have hR : B.compGeneralized (uf ≫ E.src ≫ α.app) (uf ≫ q.map) hR₀ =
        B.compGeneralized (↾fun _ : PUnit.{u + 1} ↦ α.app x) (↾fun _ ↦ q.map f.1) hRsq :=
      compGeneralized_ext B hs hm2
    exact congr_hom (hL.symm.trans (h.symm.trans hR)) PUnit.unit

private lemma smallCatObj_eqToHom_val {U : InternalCategory (Type u)}
    {a a' b b' : internalCatToSmallCatObj U} (ha : a' = a) (hb : b = b') (v : a ⟶ b) :
    (eqToHom ha ≫ v ≫ eqToHom hb : a' ⟶ b').1 = v.1 := by
  subst ha hb; simp

/-- Strict 2-functor `InternalCategory (Type u) → Cat.{u, u}`. -/
noncomputable def internalCatTypeToCat :
    StrictPseudofunctor (InternalCategory (Type u)) Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj E := Cat.of (internalCatToSmallCatObj E)
      map p := (internalFunctorToFunctor p.1).toCatHom
      map₂ α := (internalNatTransToNatTrans α).toCatHom₂
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id p := Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext rfl))
      map₂_comp {A B f g h} α β := Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext <| by
        have hcomp : (α ≫ β).app = B.compGeneralized α.app β.app (by rw [α.app_tgt, β.app_src]) :=
          rfl
        have hs1 : (↾fun _ : PUnit.{u + 1} ↦ x) ≫ α.app = ↾fun _ ↦ α.app x := by ext ⟨⟩; rfl
        have hs2 : (↾fun _ : PUnit.{u + 1} ↦ x) ≫ β.app = ↾fun _ ↦ β.app x := by ext ⟨⟩; rfl
        have hsq : (↾fun _ : PUnit.{u + 1} ↦ α.app x) ≫ B.tgt =
            (↾fun _ : PUnit.{u + 1} ↦ β.app x) ≫ B.src := by
          ext ⟨⟩; exact (congr_hom α.app_tgt x).trans (congr_hom β.app_src x).symm
        have heq := congr_hom ((compGeneralized_precomp B (↾fun _ : PUnit.{u + 1} ↦ x)
          α.app β.app (by rw [α.app_tgt, β.app_src])).trans
          (compGeneralized_ext B hs1 hs2 (h₂ := hsq))) PUnit.unit
        exact (congr_hom hcomp x).trans heq))
      map₂_whisker_left {A B D} p {q₁ q₂} α := by
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext ?_))
        let fp := (internalFunctorToFunctor p.1).toCatHom
        let fq₁ := (internalFunctorToFunctor q₁.1).toCatHom
        let fq₂ := (internalFunctorToFunctor q₂.1).toCatHom
        have hL : (internalFunctorToFunctor (p.1.comp q₁.1)).toCatHom = fp ≫ fq₁ := rfl
        have hR : fp ≫ fq₂ = (internalFunctorToFunctor (p.1.comp q₂.1)).toCatHom := rfl
        let mα : fq₁ ⟶ fq₂ := (internalNatTransToNatTrans α).toCatHom₂
        change ((internalNatTransToNatTrans (p ◁ α)).app x).1 =
          ((eqToHom hL ≫ (fp ◁ mα) ≫ eqToHom hR).toNatTrans.app x).1
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Cat.eqToHom_app _ _ hL x, Cat.eqToHom_app _ _ hR x,
          Cat.whiskerLeft_app, smallCatObj_eqToHom_val]
        rfl
      map₂_whisker_right {A B D p₁ p₂} α q := by
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext ?_))
        let fp₁ := (internalFunctorToFunctor p₁.1).toCatHom
        let fp₂ := (internalFunctorToFunctor p₂.1).toCatHom
        let fq := (internalFunctorToFunctor q.1).toCatHom
        have hL : (internalFunctorToFunctor (p₁.1.comp q.1)).toCatHom = fp₁ ≫ fq := rfl
        have hR : fp₂ ≫ fq = (internalFunctorToFunctor (p₂.1.comp q.1)).toCatHom := rfl
        let mα : fp₁ ⟶ fp₂ := (internalNatTransToNatTrans α).toCatHom₂
        change ((internalNatTransToNatTrans (α ▷ q)).app x).1 =
          ((eqToHom hL ≫ (mα ▷ fq) ≫ eqToHom hR).toNatTrans.app x).1
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Cat.eqToHom_app _ _ hL x, Cat.eqToHom_app _ _ hR x,
          Cat.whiskerRight_app, smallCatObj_eqToHom_val]
        rfl }

/-- Total morphism type `Σ (X Y : C), (X ⟶ Y)` of a category `C` (`directories.tex` Corollary
2176). -/
abbrev CatMor (C : Type u) [Category.{v} C] : Type (max u v) :=
  Σ (X Y : C), (X ⟶ Y)

/-- Source object of a total morphism `m : CatMor C`. -/
abbrev CatMor.src {C : Type u} [Category.{v} C] (m : CatMor C) : C := m.1

/-- Target object of a total morphism `m : CatMor C`. -/
abbrev CatMor.tgt {C : Type u} [Category.{v} C] (m : CatMor C) : C := m.2.1

/-- Pullback witness for composable morphism pairs in `Cat.{u, u}`. -/
theorem catMorIsPullback (C : Cat.{u, u}) :
    IsPullback
      (↾fun q : Types.PullbackObj (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src) ↦ q.1.1)
      (↾fun q ↦ q.1.2) (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src : CatMor C ⟶ C) where
  w := (Types.pullbackCone (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src : CatMor C ⟶ C)).condition
  isLimit' := ⟨(Types.pullbackLimitCone (↾CatMor.tgt : CatMor C ⟶ C) (↾CatMor.src)).isLimit⟩

lemma catMorLift_fst_apply {C : Cat.{u, u}} {W : Type u}
    (u v : W ⟶ CatMor C) (huv : u ≫ (↾CatMor.tgt : CatMor C ⟶ C) = v ≫ ↾CatMor.src) (w : W) :
    ((catMorIsPullback C).lift u v huv w).1.1 = u w := by
  have h := congr_hom ((catMorIsPullback C).lift_fst u v huv) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

lemma catMorLift_snd_apply {C : Cat.{u, u}} {W : Type u}
    (u v : W ⟶ CatMor C) (huv : u ≫ (↾CatMor.tgt : CatMor C ⟶ C) = v ≫ ↾CatMor.src) (w : W) :
    ((catMorIsPullback C).lift u v huv w).1.2 = v w := by
  have h := congr_hom ((catMorIsPullback C).lift_snd u v huv) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

lemma catMorCond_apply {C : Cat.{u, u}} {W : Type u}
    {u v : W ⟶ CatMor C} (huv : u ≫ (↾CatMor.tgt : CatMor C ⟶ C) = v ≫ ↾CatMor.src) (w : W) :
    (u w).2.1 = (v w).1 := by
  have h := congr_hom huv w
  simp only [types_comp_apply, TypeCat.ofHom_apply] at h
  exact h

end InternalCategoriesAndLifting

end Papers.arxiv_2504_19389
