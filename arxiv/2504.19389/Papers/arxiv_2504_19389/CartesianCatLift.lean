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

public import Papers.arxiv_2504_19389.CatToInternalCat

/-!
# Lifting Cartesian Monads on `Type u` to `Cat.{u, u}` and `DtryCat₀`

Formalization of Appendix B Corollary 2176 (`directories.tex` lines 2176–2178) and Section 3.3
`dtryCat0SpanTwoMonad` (lines 1474–1484) from Owen Lynch and Markus Lohmayer, *"Directories: A
Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"*
(`arXiv:2504.19389v2`), building on `CatToInternalCat`.

## Main declarations

* `liftedInternalCategory`, `LiftedCat`, `liftedCatFunctor`, `liftedHomVal`,
  `liftCartesianMonadStrictPseudofunctor`, `liftCartesianMonadUnitFunctor`,
  `liftCartesianMonadMulFunctor`, `liftCartesianMonadCatMonad`, `liftCartesianMonadToCat`:
  Corollary 2176 lifting cartesian monads on `Type u` to `CatTwoMonad.{u, u}`.
* `dtryCat0SpanTwoMonad`, `cartesianMonadLift_nonvacuity_and_sharpness`: Section 3.3 span
  2-monad `DtryCat₀` and joint non-vacuity/sharpness witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Bicategory
  ConcreteCategory

universe v u

section Corollary2176

/-! #### Corollary 2176 & Section 3.3: Lifting Cartesian Monads on `Type u` to `CatTwoMonad` -/

/-- Lifted internal category in `Type u` for a cartesian monad `(T, hT)` and `C : Cat.{u, u}`. -/
noncomputable abbrev liftedInternalCategory (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) : InternalCategory (Type u) :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  mapInternalCategory (T : Type u ⥤ Type u) (catToInternalCategory C)

/-- Lifted small category carrier `T.obj C` for a cartesian monad `(T, hT)` on `Type u` and
`C : Cat.{u, u}` (Corollary 2176, `directories.tex` lines 2176–2178). -/
noncomputable abbrev LiftedCat (T : CategoryTheory.Monad (Type u)) (hT : IsCartesianMonad T)
    (C : Cat.{u, u}) : Type u :=
  internalCatToSmallCatObj (liftedInternalCategory T hT C)

/-- Extract the underlying `T.obj (CatMor C)` datum of a morphism in `LiftedCat T hT C`. -/
@[expose]
noncomputable def liftedHomVal {T : CategoryTheory.Monad (Type u)} {hT : IsCartesianMonad T}
    {C : Cat.{u, u}} {X Y : LiftedCat T hT C} (f : X ⟶ Y) : T.obj (CatMor C) :=
  f.1

private lemma smallCatObj_eqToHom_val {U : InternalCategory (Type u)}
    {a a' b b' : internalCatToSmallCatObj U} (ha : a' = a) (hb : b = b') (v : a ⟶ b) :
    (eqToHom ha ≫ v ≫ eqToHom hb : a' ⟶ b').1 = v.1 := by
  subst ha hb; simp

private lemma catHom_comp_map {A B D : Cat.{u, u}} (F : A ⟶ B) (G : B ⟶ D) :
    (catHomToInternalFunctor (F ≫ G)).map =
      (catHomToInternalFunctor F).map ≫ (catHomToInternalFunctor G).map :=
  ConcreteCategory.hom_ext _ _ fun (_ : CatMor A) ↦ rfl

/-- Functor `LiftedCat T hT C ⥤ LiftedCat T hT D` lifted from `K : C ⥤ D`. -/
@[expose]
noncomputable def liftedCatFunctor (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) {C D : Cat.{u, u}} (K : C ⥤ D) :
    LiftedCat T hT C ⥤ LiftedCat T hT D :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  internalFunctorToFunctor
    (mapInternalFunctor (T : Type u ⥤ Type u) (catHomToInternalFunctor K.toCatHom))

@[simp]
theorem liftedCatFunctor_obj (T : CategoryTheory.Monad (Type u)) (hT : IsCartesianMonad T)
    {C D : Cat.{u, u}} (K : C ⥤ D) (X : LiftedCat T hT C) :
    (liftedCatFunctor T hT K).obj X =
      T.toFunctor.map (↾(K.obj : C → D)) (X : T.obj C) := rfl

@[simp]
theorem liftedCatFunctor_map_val (T : CategoryTheory.Monad (Type u)) (hT : IsCartesianMonad T)
    {C D : Cat.{u, u}} (K : C ⥤ D) {X Y : LiftedCat T hT C} (f : X ⟶ Y) :
    ((liftedCatFunctor T hT K).map f).1 =
      T.toFunctor.map (↾fun m : CatMor C ↦
        (⟨K.obj m.1, K.obj m.2.1, K.map m.2.2⟩ : CatMor D)) f.1 := rfl

private theorem lifted_comp_eq {T : CategoryTheory.Monad (Type u)} (hT : IsCartesianMonad T)
    {A B D : Cat.{u, u}} (F : A ⟶ B) (G : B ⟶ D) :
    (liftedCatFunctor T hT (F ≫ G).toFunctor).toCatHom =
      (liftedCatFunctor T hT F.toFunctor).toCatHom ≫
        (liftedCatFunctor T hT G.toFunctor).toCatHom := by
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  refine Cat.ext <| CategoryTheory.Functor.ext
    (fun (z : LiftedCat T hT A) ↦ by
      change T.toFunctor.map ((catHomToInternalFunctor F).obj ≫
          (catHomToInternalFunctor G).obj) z =
        (T.toFunctor.map (catHomToInternalFunctor F).obj ≫
          T.toFunctor.map (catHomToInternalFunctor G).obj) z
      rw [T.toFunctor.map_comp])
    (fun z w u ↦ Subtype.ext <| by
      simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map]
      rw [smallCatObj_eqToHom_val]
      have hmap : (mapInternalFunctor (T : Type u ⥤ Type u)
            (catHomToInternalFunctor (F ≫ G))).map =
          (mapInternalFunctor (T : Type u ⥤ Type u) (catHomToInternalFunctor F)).map ≫
            (mapInternalFunctor (T : Type u ⥤ Type u) (catHomToInternalFunctor G)).map := by
        change T.toFunctor.map (catHomToInternalFunctor (F ≫ G)).map =
          T.toFunctor.map (catHomToInternalFunctor F).map ≫
            T.toFunctor.map (catHomToInternalFunctor G).map
        rw [catHom_comp_map, T.toFunctor.map_comp]
      exact congr_hom hmap u.1)

/-- Strict 2-functor on `Cat.{u, u}` induced by a cartesian monad `(T, hT)` on `Type u`, built
explicitly from `catHomToInternalFunctor`, `mapInternalFunctor`, and `internalFunctorToFunctor` so
its object action on `C : Cat.{u, u}` is definitionally `Cat.of (LiftedCat T hT C)`. -/
@[expose]
noncomputable def liftCartesianMonadStrictPseudofunctor (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) : StrictPseudofunctor Cat.{u, u} Cat.{u, u} :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  StrictPseudofunctor.mk''
    { obj C := Cat.of (LiftedCat T hT C)
      map F := (liftedCatFunctor T hT F.toFunctor).toCatHom
      map₂ α := (internalNatTransToNatTrans
        (mapInternalNatTrans (T : Type u ⥤ Type u) (catHom₂ToInternalNatTrans α))).toCatHom₂
      map_id C := Cat.ext <| CategoryTheory.Functor.ext
        (fun (x : LiftedCat T hT C) ↦ congr_hom (T.toFunctor.map_id C) x)
        (fun x y f ↦ Subtype.ext <| by
          have hid0 : catHomToInternalFunctor (𝟙 C) =
              InternalFunctor.id (catToInternalCategory C) :=
            InternalFunctor.ext rfl (ConcreteCategory.hom_ext _ _ fun (m : CatMor C) ↦ by
              change (⟨m.1, m.2.1, m.2.2⟩ : CatMor C) = m
              cases m; rfl)
          have hid : (mapInternalFunctor (T : Type u ⥤ Type u)
              (catHomToInternalFunctor (𝟙 C))).map = 𝟙 (T.obj (CatMor C)) := by
            change T.toFunctor.map (catHomToInternalFunctor (𝟙 C)).map = 𝟙 (T.obj (CatMor C))
            rw [hid0]; exact T.toFunctor.map_id (CatMor C)
          simp only [Cat.Hom.id_toFunctor, CategoryTheory.Functor.id_map]
          have hx : (T.toFunctor.map (𝟙 (C : Type u)) x : LiftedCat T hT C) = x :=
            congr_hom (T.toFunctor.map_id C) x
          have hy : (T.toFunctor.map (𝟙 (C : Type u)) y : LiftedCat T hT C) = y :=
            congr_hom (T.toFunctor.map_id C) y
          have hR := smallCatObj_eqToHom_val (U := liftedInternalCategory T hT C)
            hx hy.symm f
          have hf1 : (mapInternalFunctor (T : Type u ⥤ Type u)
              (catHomToInternalFunctor (𝟙 C))).map f.1 = f.1 := congr_hom hid f.1
          exact hf1.trans hR.symm)
      map_comp {A B D} F G := by exact lifted_comp_eq hT F G
      map₂_id {A B} F := Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext <| by
        change T.toFunctor.map ((catHomToInternalFunctor F).obj ≫
            (catToInternalCategory B).idMor) x =
          (T.toFunctor.map (catHomToInternalFunctor F).obj ≫
            T.toFunctor.map (catToInternalCategory B).idMor) x
        rw [T.toFunctor.map_comp]))
      map₂_comp {A B f g h} α β := Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext <| by
        let TB := liftedInternalCategory T hT B
        have hcond0 : (catHom₂ToInternalNatTrans α).app ≫ (catToInternalCategory B).tgt =
            (catHom₂ToInternalNatTrans β).app ≫ (catToInternalCategory B).src :=
          ConcreteCategory.hom_ext _ _ fun (_ : (catToInternalCategory A).obj) ↦ rfl
        have h1 : (catHom₂ToInternalNatTrans (α ≫ β)).app =
            (catToInternalCategory B).compGeneralized (catHom₂ToInternalNatTrans α).app
              (catHom₂ToInternalNatTrans β).app hcond0 :=
          ConcreteCategory.hom_ext _ _ fun (X : (catToInternalCategory A).obj) ↦ by
            have hcmp := catToInternalCategory_compGeneralized_apply (C := B)
              (catHom₂ToInternalNatTrans α).app (catHom₂ToInternalNatTrans β).app hcond0 X
            rw [hcmp]
            change (⟨f.toFunctor.obj X, h.toFunctor.obj X,
                α.toNatTrans.app X ≫ β.toNatTrans.app X⟩ : CatMor B) =
              ⟨f.toFunctor.obj X, h.toFunctor.obj X,
                α.toNatTrans.app X ≫ eqToHom rfl ≫ β.toNatTrans.app X⟩
            rw [eqToHom_refl, Category.id_comp]
        have h2 := congr_hom (congrArg T.toFunctor.map h1) (x : T.obj (catToInternalCategory A).obj)
        rw [mapInternalCategory_compGeneralized] at h2
        have hs1 : (↾fun _ : PUnit.{u + 1} ↦ x) ≫
            T.toFunctor.map (catHom₂ToInternalNatTrans α).app =
            ↾fun _ ↦ T.toFunctor.map (catHom₂ToInternalNatTrans α).app x := by ext ⟨⟩; rfl
        have hs2 : (↾fun _ : PUnit.{u + 1} ↦ x) ≫
            T.toFunctor.map (catHom₂ToInternalNatTrans β).app =
            ↾fun _ ↦ T.toFunctor.map (catHom₂ToInternalNatTrans β).app x := by ext ⟨⟩; rfl
        have hsq : (↾fun _ : PUnit.{u + 1} ↦ T.toFunctor.map (catHom₂ToInternalNatTrans α).app x) ≫
              TB.tgt =
            (↾fun _ : PUnit.{u + 1} ↦ T.toFunctor.map (catHom₂ToInternalNatTrans β).app x) ≫
              TB.src := by
          ext ⟨⟩
          exact (congr_hom (mapInternalNatTrans (T : Type u ⥤ Type u)
              (catHom₂ToInternalNatTrans α)).app_tgt x).trans
            (congr_hom (mapInternalNatTrans (T : Type u ⥤ Type u)
              (catHom₂ToInternalNatTrans β)).app_src x).symm
        have hsq₀ : (T.toFunctor.map (catHom₂ToInternalNatTrans α).app) ≫ TB.tgt =
            (T.toFunctor.map (catHom₂ToInternalNatTrans β).app) ≫ TB.src := by
          change T.toFunctor.map (catHom₂ToInternalNatTrans α).app ≫
              T.toFunctor.map (catToInternalCategory B).tgt =
            T.toFunctor.map (catHom₂ToInternalNatTrans β).app ≫
              T.toFunctor.map (catToInternalCategory B).src
          rw [← T.toFunctor.map_comp, ← T.toFunctor.map_comp, hcond0]
        have hpre := compGeneralized_precomp TB (↾fun _ : PUnit.{u + 1} ↦ x)
          (T.toFunctor.map (catHom₂ToInternalNatTrans α).app)
          (T.toFunctor.map (catHom₂ToInternalNatTrans β).app) hsq₀
        have heq := congr_hom (hpre.trans (compGeneralized_ext TB hs1 hs2 (h₂ := hsq))) PUnit.unit
        exact h2.trans heq))
      map₂_whisker_left {A B D} F {G₁ G₂} α := by
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext ?_))
        let mF := (liftedCatFunctor T hT F.toFunctor).toCatHom
        let mG₁ := (liftedCatFunctor T hT G₁.toFunctor).toCatHom
        let mG₂ := (liftedCatFunctor T hT G₂.toFunctor).toCatHom
        let mFG₁ := (liftedCatFunctor T hT (F ≫ G₁).toFunctor).toCatHom
        let mFG₂ := (liftedCatFunctor T hT (F ≫ G₂).toFunctor).toCatHom
        have hL : mFG₁ = mF ≫ mG₁ := lifted_comp_eq hT F G₁
        have hR : mF ≫ mG₂ = mFG₂ := (lifted_comp_eq hT F G₂).symm
        let mα : mG₁ ⟶ mG₂ := (internalNatTransToNatTrans
          (mapInternalNatTrans (T : Type u ⥤ Type u) (catHom₂ToInternalNatTrans α))).toCatHom₂
        let mFα : mFG₁ ⟶ mFG₂ := (internalNatTransToNatTrans
          (mapInternalNatTrans (T : Type u ⥤ Type u)
            (catHom₂ToInternalNatTrans (F ◁ α)))).toCatHom₂
        have happ : (catHom₂ToInternalNatTrans (F ◁ α)).app =
            (catHomToInternalFunctor F).obj ≫ (catHom₂ToInternalNatTrans α).app :=
          ConcreteCategory.hom_ext _ _ fun (_ : (catToInternalCategory A).obj) ↦ rfl
        have hnat : mFα = eqToHom hL ≫ (mF ◁ mα) ≫ eqToHom hR := by
          refine Cat.Hom₂.ext (NatTrans.ext (funext fun z ↦ Subtype.ext ?_))
          rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app _ _ hL z,
            Cat.eqToHom_app _ _ hR z, Cat.whiskerLeft_app, smallCatObj_eqToHom_val]
          have hc : T.toFunctor.map (catHom₂ToInternalNatTrans (F ◁ α)).app =
              T.toFunctor.map (catHomToInternalFunctor F).obj ≫
                T.toFunctor.map (catHom₂ToInternalNatTrans α).app := by
            rw [happ, T.toFunctor.map_comp]
          exact congr_hom hc z
        exact congrArg (fun η : mFG₁ ⟶ mFG₂ ↦ (η.toNatTrans.app x).1) hnat
      map₂_whisker_right {A B D p₁ p₂} α q := by
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Subtype.ext ?_))
        let mp₁ := (liftedCatFunctor T hT p₁.toFunctor).toCatHom
        let mp₂ := (liftedCatFunctor T hT p₂.toFunctor).toCatHom
        let mq := (liftedCatFunctor T hT q.toFunctor).toCatHom
        let mp₁q := (liftedCatFunctor T hT (p₁ ≫ q).toFunctor).toCatHom
        let mp₂q := (liftedCatFunctor T hT (p₂ ≫ q).toFunctor).toCatHom
        have hL : mp₁q = mp₁ ≫ mq := lifted_comp_eq hT p₁ q
        have hR : mp₂ ≫ mq = mp₂q := (lifted_comp_eq hT p₂ q).symm
        let mα : mp₁ ⟶ mp₂ := (internalNatTransToNatTrans
          (mapInternalNatTrans (T : Type u ⥤ Type u) (catHom₂ToInternalNatTrans α))).toCatHom₂
        let mαq : mp₁q ⟶ mp₂q := (internalNatTransToNatTrans
          (mapInternalNatTrans (T : Type u ⥤ Type u)
            (catHom₂ToInternalNatTrans (α ▷ q)))).toCatHom₂
        have happ : (catHom₂ToInternalNatTrans (α ▷ q)).app =
            (catHom₂ToInternalNatTrans α).app ≫ (catHomToInternalFunctor q).map :=
          ConcreteCategory.hom_ext _ _ fun (_ : (catToInternalCategory A).obj) ↦ rfl
        have hnat : mαq = eqToHom hL ≫ (mα ▷ mq) ≫ eqToHom hR := by
          refine Cat.Hom₂.ext (NatTrans.ext (funext fun z ↦ Subtype.ext ?_))
          rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app _ _ hL z,
            Cat.eqToHom_app _ _ hR z, Cat.whiskerRight_app, smallCatObj_eqToHom_val]
          have hc : T.toFunctor.map (catHom₂ToInternalNatTrans (α ▷ q)).app =
              T.toFunctor.map (catHom₂ToInternalNatTrans α).app ≫
                T.toFunctor.map (catHomToInternalFunctor q).map := by
            rw [happ, T.toFunctor.map_comp]
          exact congr_hom hc z
        exact congrArg (fun η : mp₁q ⟶ mp₂q ↦ (η.toNatTrans.app x).1) hnat }

/-- Underlying object carrier of `(liftCartesianMonadStrictPseudofunctor T hT).obj C` is
`T.obj C`. -/
@[simp]
theorem liftCartesianMonadStrictPseudofunctor_obj_carrier (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    ((liftCartesianMonadStrictPseudofunctor T hT).obj C : Type u) = T.obj C := rfl

/-- Unit functor `C ⥤ LiftedCat T hT C` induced by `T.η`. -/
@[expose]
noncomputable def liftCartesianMonadUnitFunctor (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) : C ⥤ LiftedCat T hT C :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  let EC := catToInternalCategory C
  let objFn : C → LiftedCat T hT C := T.η.app C
  { obj := objFn
    map := fun {X Y} f ↦
      (⟨T.η.app (CatMor C) ⟨X, Y, f⟩,
        congr_hom (T.η.naturality (↾CatMor.src : CatMor C ⟶ C)).symm ⟨X, Y, f⟩,
        congr_hom (T.η.naturality (↾CatMor.tgt : CatMor C ⟶ C)).symm ⟨X, Y, f⟩⟩ :
        objFn X ⟶ objFn Y)
    map_id := fun X ↦ Subtype.ext <| by
      change T.η.app (CatMor C) ⟨X, X, 𝟙 X⟩ = T.toFunctor.map EC.idMor (T.η.app C X)
      exact congr_hom (T.η.naturality EC.idMor) X
    map_comp := fun {X Y Z} f g ↦ Subtype.ext <| by
      let ηInt := mapInternalFunctorOfNatTrans T.η EC
      let uf : PUnit.{u + 1} ⟶ EC.mor := ↾fun _ ↦ (⟨X, Y, f⟩ : CatMor C)
      let ug : PUnit.{u + 1} ⟶ EC.mor := ↾fun _ ↦ (⟨Y, Z, g⟩ : CatMor C)
      have hfg : uf ≫ EC.tgt = ug ≫ EC.src := rfl
      have h := congr_hom (map_compGeneralized ηInt uf ug hfg) PUnit.unit
      have hcompC : EC.compGeneralized uf ug hfg PUnit.unit = ⟨X, Z, f ≫ g⟩ := by
        change (catToInternalCategory C).compGeneralized uf ug hfg PUnit.unit = _
        rw [catToInternalCategory_compGeneralized_apply]
        change (⟨X, Z, f ≫ eqToHom rfl ≫ g⟩ : CatMor C) = ⟨X, Z, f ≫ g⟩
        rw [eqToHom_refl, Category.id_comp]
      have hlhs : ((mapInternalCategory (𝟭 (Type u)) EC).compGeneralized uf ug hfg ≫ ηInt.map)
            PUnit.unit = T.η.app (CatMor C) ⟨X, Z, f ≫ g⟩ := by
        have hlift : (EC.isPullback.map (𝟭 (Type u))).lift uf ug hfg =
            EC.isPullback.lift uf ug hfg :=
          EC.isPullback.hom_ext (by simp) (by simp)
        have hcomp_id : (mapInternalCategory (𝟭 (Type u)) EC).compGeneralized
              (uf : PUnit.{u + 1} ⟶ (mapInternalCategory (𝟭 (Type u)) EC).mor)
              ug hfg PUnit.unit =
            EC.compGeneralized uf ug hfg PUnit.unit :=
          congr_hom (congrArg (· ≫ EC.compMor) hlift) PUnit.unit
        change T.η.app (CatMor C)
            ((mapInternalCategory (𝟭 (Type u)) EC).compGeneralized uf ug hfg PUnit.unit) = _
        rw [hcomp_id, hcompC]
      exact hlhs.symm.trans h }

@[simp]
theorem liftCartesianMonadUnitFunctor_obj (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) (X : C) :
    (liftCartesianMonadUnitFunctor T hT C).obj X = T.η.app C X := rfl

@[simp]
theorem liftCartesianMonadUnitFunctor_map_val (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) {X Y : C} (f : X ⟶ Y) :
    ((liftCartesianMonadUnitFunctor T hT C).map f).1 = T.η.app (CatMor C) ⟨X, Y, f⟩ := rfl

/-- Multiplication functor `LiftedCat T hT (Cat.of (LiftedCat T hT C)) ⥤ LiftedCat T hT C`
induced by `T.μ`. -/
@[expose]
noncomputable def liftCartesianMonadMulFunctor (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    LiftedCat T hT (Cat.of (LiftedCat T hT C)) ⥤ LiftedCat T hT C :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  let EC := catToInternalCategory C
  let TEC := liftedInternalCategory T hT C
  let C1 : Cat.{u, u} := Cat.of (LiftedCat T hT C)
  let fmap : (catToInternalCategory C1).mor ⟶ TEC.mor :=
    ↾fun (m : CatMor C1) ↦ (m.2.2 : (m.1 : LiftedCat T hT C) ⟶ m.2.1).1
  let can : InternalFunctor (catToInternalCategory C1) TEC :=
    { obj := (𝟙 (T.obj C) : (catToInternalCategory C1).obj ⟶ TEC.obj)
      map := fmap
      map_src := ConcreteCategory.hom_ext _ _ fun (m : CatMor C1) ↦ m.2.2.2.1
      map_tgt := ConcreteCategory.hom_ext _ _ fun (m : CatMor C1) ↦ m.2.2.2.2
      idMor_map := rfl
      compMor_map := by
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨⟨(A : LiftedCat T hT C), B, (f : A ⟶ B)⟩,
          ⟨B', (D : LiftedCat T hT C), (g : B' ⟶ D)⟩⟩, hq⟩
        have heq : B = B' := hq; subst heq
        let p0 : (catToInternalCategory C1).compDom := ⟨(⟨A, B, f⟩, ⟨B, D, g⟩), rfl⟩
        have hcond : ((catToInternalCategory C1).fst ≫ fmap) ≫ TEC.tgt =
            ((catToInternalCategory C1).snd ≫ fmap) ≫ TEC.src := by
          ext ⟨⟨⟨_, _, u1⟩, ⟨_, _, u2⟩⟩, hu⟩
          change TEC.tgt u1.1 = TEC.src u2.1
          exact u1.2.2.trans (hu.trans u2.2.1.symm)
        have hl : TEC.isPullback.lift (↾fun _ : PUnit.{u + 1} ↦ f.1) (↾fun _ ↦ g.1)
              (by ext ⟨⟩; exact f.2.2.trans g.2.1.symm) =
            (↾fun _ : PUnit.{u + 1} ↦ p0) ≫
              TEC.isPullback.lift ((catToInternalCategory C1).fst ≫ fmap)
                ((catToInternalCategory C1).snd ≫ fmap) hcond :=
          TEC.isPullback.hom_ext
            (by rw [IsPullback.lift_fst, Category.assoc, IsPullback.lift_fst]; ext ⟨⟩; rfl)
            (by rw [IsPullback.lift_snd, Category.assoc, IsPullback.lift_snd]; ext ⟨⟩; rfl)
        have hcomp : ((catToInternalCategory C1).compMor ≫ fmap) p0 =
            TEC.compGeneralized (↾fun _ : PUnit.{u + 1} ↦ f.1) (↾fun _ ↦ g.1)
              (by ext ⟨⟩; exact f.2.2.trans g.2.1.symm) PUnit.unit := by
          change (f ≫ eqToHom rfl ≫ g).1 = _
          rw [eqToHom_refl, Category.id_comp]; rfl
        rw [hcomp, InternalCategory.compGeneralized_def]
        exact congr_hom (congrArg (· ≫ TEC.compMor) hl) PUnit.unit }
  let μEC : InternalFunctor (mapInternalCategory (T : Type u ⥤ Type u) TEC) TEC :=
    liftMonadMulInternalFunctor T EC
  internalFunctorToFunctor ((mapInternalFunctor (T : Type u ⥤ Type u) can).comp μEC)

private lemma liftedCat_eq_of_val {T : CategoryTheory.Monad (Type u)} {hT : IsCartesianMonad T}
    {C : Cat.{u, u}} {a a' b b' : LiftedCat T hT C} (ha : a' = a) (hb : b = b')
    (v : a ⟶ b) (w : a' ⟶ b') (h : w.1 = v.1) :
    w = eqToHom ha ≫ v ≫ eqToHom hb :=
  Subtype.ext (h.trans (smallCatObj_eqToHom_val (U := liftedInternalCategory T hT C) ha hb v).symm)

private lemma liftCartesianMonadMulFunctor_obj_eq (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) (x : T.obj (T.obj C)) :
    (liftCartesianMonadMulFunctor T hT C).obj x = T.μ.app C x :=
  congrArg (T.μ.app C) (congr_hom (T.toFunctor.map_id (T.obj C)) x)

@[simp]
theorem liftCartesianMonadMulFunctor_obj (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) (x : LiftedCat T hT (Cat.of (LiftedCat T hT C))) :
    (liftCartesianMonadMulFunctor T hT C).obj x = T.μ.app C x :=
  liftCartesianMonadMulFunctor_obj_eq T hT C x

@[simp]
theorem liftCartesianMonadMulFunctor_map_val (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u})
    {X Y : LiftedCat T hT (Cat.of (LiftedCat T hT C))} (f : X ⟶ Y) :
    ((liftCartesianMonadMulFunctor T hT C).map f).1 =
      T.μ.app (CatMor C) (T.toFunctor.map (↾fun (m : CatMor (LiftedCat T hT C)) ↦
        (m.2.2 : (m.1 : LiftedCat T hT C) ⟶ m.2.1).1) f.1) := rfl

private theorem liftCartesianMonadCatMonad_η_nat (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) {C D : Cat.{u, u}} (K : C ⟶ D) :
    K ≫ (liftCartesianMonadUnitFunctor T hT D).toCatHom =
      (liftCartesianMonadUnitFunctor T hT C).toCatHom ≫
        (liftedCatFunctor T hT K.toFunctor).toCatHom :=
  Cat.ext <| CategoryTheory.Functor.ext
    (fun X ↦ congr_hom (T.η.naturality (↾(K.toFunctor.obj : C → D))) X)
    (fun X Y f ↦ liftedCat_eq_of_val _ _ _ _ <| by
      change ((liftCartesianMonadUnitFunctor T hT D).map (K.toFunctor.map f)).1 =
        ((liftedCatFunctor T hT K.toFunctor).map ((liftCartesianMonadUnitFunctor T hT C).map f)).1
      rw [liftCartesianMonadUnitFunctor_map_val, liftedCatFunctor_map_val,
        liftCartesianMonadUnitFunctor_map_val]
      exact congr_hom (T.η.naturality
        ((catHomToInternalFunctor K).map : CatMor C ⟶ CatMor D)) ⟨X, Y, f⟩)

private theorem liftCartesianMonadCatMonad_μ_nat (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) {C D : Cat.{u, u}} (K : C ⟶ D) :
    (liftedCatFunctor T hT (liftedCatFunctor T hT K.toFunctor)).toCatHom ≫
      (liftCartesianMonadMulFunctor T hT D).toCatHom =
      (liftCartesianMonadMulFunctor T hT C).toCatHom ≫
        (liftedCatFunctor T hT K.toFunctor).toCatHom :=
  Cat.ext <| CategoryTheory.Functor.ext
    (fun X ↦ by
      change (liftCartesianMonadMulFunctor T hT D).obj
          ((liftedCatFunctor T hT (liftedCatFunctor T hT K.toFunctor)).obj X) =
        (liftedCatFunctor T hT K.toFunctor).obj ((liftCartesianMonadMulFunctor T hT C).obj X)
      have h1 := liftCartesianMonadMulFunctor_obj T hT D
        ((liftedCatFunctor T hT (liftedCatFunctor T hT K.toFunctor)).obj X)
      have hlk : (↾(liftedCatFunctor T hT K.toFunctor).obj :
          (T.obj C : Type u) ⟶ (T.obj D : Type u)) =
          T.toFunctor.map (↾(K.toFunctor.obj : C → D)) :=
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      have h1' : T.μ.app D (T.toFunctor.map (↾(liftedCatFunctor T hT K.toFunctor).obj) X) =
          T.μ.app D (T.toFunctor.map (T.toFunctor.map (↾(K.toFunctor.obj : C → D))) X) :=
        congrArg (fun φ : T.obj C ⟶ T.obj D ↦ T.μ.app D (T.toFunctor.map φ X)) hlk
      have h2 := congr_hom (T.μ.naturality (↾(K.toFunctor.obj : C → D))) X
      have h3 := congrArg (T.toFunctor.map (↾(K.toFunctor.obj : C → D)))
        (liftCartesianMonadMulFunctor_obj T hT C X).symm
      exact h1.trans (h1'.trans (h2.trans h3)))
    (fun X Y f ↦ liftedCat_eq_of_val _ _ _ _ <| by
      let uC : CatMor (Cat.of (LiftedCat T hT C)) ⟶ T.obj (CatMor C) := ↾fun m ↦ m.2.2.1
      let uD : CatMor (Cat.of (LiftedCat T hT D)) ⟶ T.obj (CatMor D) := ↾fun m ↦ m.2.2.1
      let k : CatMor C ⟶ CatMor D := (catHomToInternalFunctor K).map
      let lk : CatMor (Cat.of (LiftedCat T hT C)) ⟶ CatMor (Cat.of (LiftedCat T hT D)) :=
        (catHomToInternalFunctor (liftedCatFunctor T hT K.toFunctor).toCatHom).map
      have hsq : lk ≫ uD = uC ≫ T.toFunctor.map k := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      have hNat : T.toFunctor.map lk ≫ T.toFunctor.map uD ≫ T.μ.app (CatMor D) =
          T.toFunctor.map uC ≫ T.μ.app (CatMor C) ≫ T.toFunctor.map k := by
        rw [← T.toFunctor.map_comp_assoc, hsq, T.toFunctor.map_comp, Category.assoc]
        exact congrArg (T.toFunctor.map uC ≫ ·) (T.μ.naturality k)
      exact congr_hom hNat f.1)

private theorem liftCartesianMonadCatMonad_assoc (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    (liftedCatFunctor T hT (liftCartesianMonadMulFunctor T hT C)).toCatHom ≫
      (liftCartesianMonadMulFunctor T hT C).toCatHom =
      (liftCartesianMonadMulFunctor T hT (Cat.of (LiftedCat T hT C))).toCatHom ≫
      (liftCartesianMonadMulFunctor T hT C).toCatHom :=
  Cat.ext <| CategoryTheory.Functor.ext
    (fun X ↦ by
      change (liftCartesianMonadMulFunctor T hT C).obj
          ((liftedCatFunctor T hT (liftCartesianMonadMulFunctor T hT C)).obj X) =
        (liftCartesianMonadMulFunctor T hT C).obj
          ((liftCartesianMonadMulFunctor T hT (Cat.of (LiftedCat T hT C))).obj X)
      let mObj : (T.obj (T.obj C) : Type u) ⟶ (T.obj C : Type u) :=
        ↾fun x ↦ (liftCartesianMonadMulFunctor T hT C).obj x
      have h1 : (liftCartesianMonadMulFunctor T hT C).obj
            ((liftedCatFunctor T hT (liftCartesianMonadMulFunctor T hT C)).obj X) =
          T.μ.app C (T.toFunctor.map mObj X) :=
        liftCartesianMonadMulFunctor_obj T hT C _
      have hμeq : mObj = T.μ.app C :=
        ConcreteCategory.hom_ext _ _ fun x ↦ liftCartesianMonadMulFunctor_obj_eq T hT C x
      have h2 : T.μ.app C (T.toFunctor.map mObj X) = T.μ.app C (T.toFunctor.map (T.μ.app C) X) :=
        congrArg (fun φ : T.obj (T.obj C) ⟶ T.obj C ↦ T.μ.app C (T.toFunctor.map φ X)) hμeq
      have h3 := congr_hom (T.assoc C) X
      have h4a : (T.μ.app (T.obj C) X : LiftedCat T hT (Cat.of (LiftedCat T hT C))) =
          T.μ.app (Cat.of (LiftedCat T hT C)) X := rfl
      have h4 := congrArg (T.μ.app C)
        (h4a.trans (liftCartesianMonadMulFunctor_obj T hT (Cat.of (LiftedCat T hT C)) X).symm)
      have h5 := (liftCartesianMonadMulFunctor_obj T hT C
        ((liftCartesianMonadMulFunctor T hT (Cat.of (LiftedCat T hT C))).obj X)).symm
      exact h1.trans (h2.trans (h3.trans (h4.trans h5))))
    (fun X Y f ↦ liftedCat_eq_of_val _ _ _ _ <| by
      let C1 : Cat.{u, u} := Cat.of (LiftedCat T hT C)
      let uC : CatMor C1 ⟶ T.obj (CatMor C) := ↾fun m ↦ m.2.2.1
      let uC1 : CatMor (Cat.of (LiftedCat T hT C1)) ⟶ T.obj (CatMor C1) := ↾fun m ↦ m.2.2.1
      let mMap : CatMor (Cat.of (LiftedCat T hT C1)) ⟶ CatMor C1 :=
        (catHomToInternalFunctor (liftCartesianMonadMulFunctor T hT C).toCatHom).map
      have hsq : mMap ≫ uC = uC1 ≫ T.toFunctor.map uC ≫ T.μ.app (CatMor C) :=
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      have hAssoc : T.toFunctor.map mMap ≫ T.toFunctor.map uC ≫ T.μ.app (CatMor C) =
          T.toFunctor.map uC1 ≫ T.μ.app (CatMor C1) ≫ T.toFunctor.map uC ≫ T.μ.app (CatMor C) := by
        rw [← T.toFunctor.map_comp_assoc, hsq, T.toFunctor.map_comp, T.toFunctor.map_comp,
          Category.assoc, Category.assoc, T.assoc (CatMor C)]
        exact congrArg (T.toFunctor.map uC1 ≫ ·) (T.μ.naturality_assoc uC (T.μ.app (CatMor C)))
      exact congr_hom hAssoc f.1)

private theorem liftCartesianMonadCatMonad_left_unit (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    (liftCartesianMonadUnitFunctor T hT (Cat.of (LiftedCat T hT C))).toCatHom ≫
      (liftCartesianMonadMulFunctor T hT C).toCatHom =
      𝟙 (Cat.of (LiftedCat T hT C)) :=
  Cat.ext <| CategoryTheory.Functor.ext
    (fun X ↦ (liftCartesianMonadMulFunctor_obj T hT C _).trans (congr_hom (T.left_unit C) X))
    (fun X Y f ↦ liftedCat_eq_of_val _ _ _ _ <| by
      let uC : CatMor (Cat.of (LiftedCat T hT C)) ⟶ T.obj (CatMor C) := ↾fun m ↦ m.2.2.1
      have h1 := congrArg (T.μ.app (CatMor C)) (congr_hom (T.η.naturality uC).symm ⟨X, Y, f⟩)
      exact h1.trans (congr_hom (T.left_unit (CatMor C)) f.1))

private theorem liftCartesianMonadCatMonad_right_unit (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    (liftedCatFunctor T hT (liftCartesianMonadUnitFunctor T hT C)).toCatHom ≫
      (liftCartesianMonadMulFunctor T hT C).toCatHom =
      𝟙 (Cat.of (LiftedCat T hT C)) :=
  Cat.ext <| CategoryTheory.Functor.ext
    (fun X ↦ (liftCartesianMonadMulFunctor_obj T hT C _).trans (congr_hom (T.right_unit C) X))
    (fun X Y f ↦ liftedCat_eq_of_val _ _ _ _ <| by
      let uC : CatMor (Cat.of (LiftedCat T hT C)) ⟶ T.obj (CatMor C) := ↾fun m ↦ m.2.2.1
      let ηF : CatMor C ⟶ CatMor (Cat.of (LiftedCat T hT C)) :=
        (catHomToInternalFunctor (liftCartesianMonadUnitFunctor T hT C).toCatHom).map
      have hsq : ηF ≫ uC = T.η.app (CatMor C) := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      have hR : T.toFunctor.map ηF ≫ T.toFunctor.map uC ≫ T.μ.app (CatMor C) =
          𝟙 (T.obj (CatMor C)) := by
        rw [← T.toFunctor.map_comp_assoc, hsq, T.right_unit (CatMor C)]
      exact congr_hom hR f.1)

/-- Underlying 1-category `Monad Cat.{u, u}` obtained by lifting `(T, hT)` on `Type u`
(Corollary 2176). -/
@[expose]
noncomputable def liftCartesianMonadCatMonad (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) : CategoryTheory.Monad Cat.{u, u} :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : Type u ⥤ Type u) := hT.preservesPullbacks
  { toFunctor := (liftCartesianMonadStrictPseudofunctor T hT).toFunctor
    η :=
      { app C := (liftCartesianMonadUnitFunctor T hT C).toCatHom
        naturality {C D} K := by exact liftCartesianMonadCatMonad_η_nat T hT K }
    μ :=
      { app C := (liftCartesianMonadMulFunctor T hT C).toCatHom
        naturality {C D} K := by exact liftCartesianMonadCatMonad_μ_nat T hT K }
    assoc C := by exact liftCartesianMonadCatMonad_assoc T hT C
    left_unit C := by exact liftCartesianMonadCatMonad_left_unit T hT C
    right_unit C := by exact liftCartesianMonadCatMonad_right_unit T hT C }

/-- Corollary 2176 (`directories.tex` lines 2176–2178): lifting any cartesian monad `(T, hT)` on
`Type u` to a strict 2-monad `CatTwoMonad.{u, u}` on `Cat.{u, u}` via `catTwoMonadOfMonad`. -/
@[expose]
noncomputable def liftCartesianMonadToCat (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) : CatTwoMonad.{u, u} :=
  catTwoMonadOfMonad (liftCartesianMonadStrictPseudofunctor T hT)
    (liftCartesianMonadCatMonad T hT) rfl

/-- Underlying strict 2-functor of `liftCartesianMonadToCat T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_toStrictPseudofunctor (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) :
    (liftCartesianMonadToCat T hT).toStrictPseudofunctor =
      liftCartesianMonadStrictPseudofunctor T hT := rfl

/-- Object carrier of `(liftCartesianMonadToCat T hT).toStrictPseudofunctor.obj C` is `T.obj C`. -/
@[simp]
theorem liftCartesianMonadToCat_obj_carrier (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    ((liftCartesianMonadToCat T hT).toStrictPseudofunctor.obj C : Type u) = T.obj C := rfl

/-- Underlying 1-monad of `liftCartesianMonadToCat T hT` is `liftCartesianMonadCatMonad T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_toMonad (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) :
    (liftCartesianMonadToCat T hT).toMonad = liftCartesianMonadCatMonad T hT :=
  catTwoMonadOfMonad_toMonad _ _ _

/-- Unit component of `liftCartesianMonadToCat T hT` is `liftCartesianMonadUnitFunctor`. -/
theorem liftCartesianMonadToCat_η_app (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    (liftCartesianMonadToCat T hT).η.app C = (liftCartesianMonadUnitFunctor T hT C).toCatHom := rfl

/-- Multiplication component of `liftCartesianMonadToCat T hT` is `liftCartesianMonadMulFunctor`. -/
theorem liftCartesianMonadToCat_μ_app (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) :
    (liftCartesianMonadToCat T hT).μ.app C = (liftCartesianMonadMulFunctor T hT C).toCatHom := rfl

/-- Functorial action of `liftCartesianMonadToCat T hT` on `K : C ⟶ D` is `liftedCatFunctor`. -/
theorem liftCartesianMonadToCat_map (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) {C D : Cat.{u, u}} (K : C ⟶ D) :
    (liftCartesianMonadToCat T hT).toStrictPseudofunctor.map K =
      (liftedCatFunctor T hT K.toFunctor).toCatHom := rfl

/-- Unit object action of `liftCartesianMonadToCat T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_η_obj (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) (X : C) :
    ((liftCartesianMonadToCat T hT).η.app C).toFunctor.obj X =
      (T.η.app C X : LiftedCat T hT C) := rfl

/-- Unit morphism action of `liftCartesianMonadToCat T hT` on total morphisms. -/
@[simp]
theorem liftCartesianMonadToCat_η_map_val (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u}) {X Y : C} (f : X ⟶ Y) :
    liftedHomVal (((liftCartesianMonadToCat T hT).η.app C).toFunctor.map f) =
      T.η.app (CatMor C) ⟨X, Y, f⟩ := rfl

/-- Multiplication object action of `liftCartesianMonadToCat T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_μ_obj (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u})
    (X : LiftedCat T hT (Cat.of (LiftedCat T hT C))) :
    ((liftCartesianMonadToCat T hT).μ.app C).toFunctor.obj X =
      (T.μ.app C (X : T.obj (T.obj C)) : LiftedCat T hT C) :=
  liftCartesianMonadMulFunctor_obj T hT C X

/-- Multiplication morphism action of `liftCartesianMonadToCat T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_μ_map_val (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) (C : Cat.{u, u})
    {X Y : LiftedCat T hT (Cat.of (LiftedCat T hT C))} (f : X ⟶ Y) :
    liftedHomVal (((liftCartesianMonadToCat T hT).μ.app C).toFunctor.map f) =
      T.μ.app (CatMor C) (T.toFunctor.map (↾fun (m : CatMor (LiftedCat T hT C)) ↦
        (m.2.2 : (m.1 : LiftedCat T hT C) ⟶ m.2.1).1) f.1) := rfl

/-- Functorial object action of `liftCartesianMonadToCat T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_map_obj (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) {C D : Cat.{u, u}} (K : C ⟶ D) (X : LiftedCat T hT C) :
    ((liftCartesianMonadStrictPseudofunctor T hT).map K).toFunctor.obj X =
      (T.toFunctor.map (↾(K.toFunctor.obj : C → D)) (X : T.obj C) : LiftedCat T hT D) := rfl

/-- Functorial morphism action of `liftCartesianMonadToCat T hT`. -/
@[simp]
theorem liftCartesianMonadToCat_map_map_val (T : CategoryTheory.Monad (Type u))
    (hT : IsCartesianMonad T) {C D : Cat.{u, u}} (K : C ⟶ D)
    {X Y : LiftedCat T hT C} (f : X ⟶ Y) :
    liftedHomVal (((liftCartesianMonadStrictPseudofunctor T hT).map K).toFunctor.map f) =
      T.toFunctor.map (↾fun m : CatMor C ↦ (⟨K.toFunctor.obj m.1, K.toFunctor.obj m.2.1,
        K.toFunctor.map m.2.2⟩ : CatMor D)) f.1 := rfl

/-- Section 3.3 (`directories.tex` Definition 1474 & Proposition 1478, lines 1474–1484): the span
2-monad `DtryCat₀` on `Cat.{u, u}` obtained by lifting the cartesian directory monad
`dtryMonad Sym` via `liftCartesianMonadToCat`. -/
@[expose]
noncomputable def dtryCat0SpanTwoMonad (Sym : Type u) : CatTwoMonad.{u, u} :=
  liftCartesianMonadToCat (dtryMonad Sym) (isCartesianMonad_dtry Sym)

/-- Object carrier of `(dtryCat0SpanTwoMonad Sym).toStrictPseudofunctor.obj C` is `Dtry Sym C`. -/
@[simp]
theorem dtryCat0SpanTwoMonad_obj_carrier (Sym : Type u) (C : Cat.{u, u}) :
    ((dtryCat0SpanTwoMonad Sym).toStrictPseudofunctor.obj C : Type u) = Dtry Sym C := rfl

/-! #### Non-Vacuity & Sharpness Witnesses -/

/-- Joint non-vacuity and sharpness for cartesian polynomial transformations, cartesian monads, and
2-monad lifting:
1. A polynomial morphism with non-bijective direction map (`Bool → PUnit` on directions) fails
   `IsCartesianNatTrans`.
2. The terminal monad `Monad.constPUnitMonad` fails `IsCartesianMonad`.
3. `dtryMonad (ULift.{u} Bool)` satisfies `IsCartesianMonad` and lifts via
   `dtryCat0SpanTwoMonad` to a `CatTwoMonad.{u, u}` sending
   `Cat.of (Discrete (ULift.{u} Bool))` to a nontrivial category. -/
theorem cartesianMonadLift_nonvacuity_and_sharpness :
    (∃ (P Q : PFunctor.{u, u}) (f : PFunctorHom P Q),
      (¬ ∀ a : P.A, Function.Bijective (f.onDir a)) ∧ ¬ IsCartesianNatTrans (toNatTrans f)) ∧
    ¬ IsCartesianMonad CategoryTheory.Monad.constPUnitMonad ∧
    IsCartesianMonad (dtryMonad (ULift.{u} Bool)) ∧
    Nontrivial ((dtryCat0SpanTwoMonad (ULift.{u} Bool)).toStrictPseudofunctor.obj
      (Cat.of (Discrete (ULift.{u} Bool)))) := by
  refine ⟨?_, CategoryTheory.Monad.not_isCartesianMonad_constPUnitMonad,
    isCartesianMonad_dtry (ULift.{u} Bool), ?_⟩
  · let P : PFunctor.{u, u} := ⟨PUnit.{u + 1}, fun _ ↦ PUnit.{u + 1}⟩
    let Q : PFunctor.{u, u} := ⟨PUnit.{u + 1}, fun _ ↦ ULift.{u} Bool⟩
    let f : PFunctorHom P Q := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ PUnit.unit⟩
    have hnotbij : ¬ ∀ a : P.A, Function.Bijective (f.onDir a) := by
      intro h
      have hinj := (h PUnit.unit).1
      have heq : (ULift.up true : ULift.{u} Bool) = ULift.up false := hinj rfl
      cases ULift.up.inj heq
    exact ⟨P, Q, f, hnotbij, fun hc ↦ hnotbij ((isCartesianNatTrans_toNatTrans_iff f).mp hc)⟩
  · exact ⟨⟨(none : Dtry (ULift.{u} Bool) (Discrete (ULift.{u} Bool))),
      some (FreeTree.pure (⟨ULift.up true⟩ : Discrete (ULift.{u} Bool))),
      fun h ↦ by cases h⟩⟩

end Corollary2176

end Papers.arxiv_2504_19389
