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

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finset.Sort

/-!
# The `Fam` Construction and Free Coproduct / Product Completions

Formalization of Section 3.2 (lines 1374–1449) of Lynch and Lohmayer (2025, `arXiv:2504.19389v2`):
the free (finite) coproduct and product completions (`Fam`, `FinFam`, `FamOp`, `FinFamOp`) and
their bijective, canonical-index, and ordered variations (`FinFamIso`, `FinFamFunEq`,
`FinFamFunEqOp`, `FinFamEq`, `FinFamOrdFun`, `FinFamOrdIso`, `FinFamOrdEq`) with universal
properties and equivalences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

universe w v u v₁ u₁ v₂ u₂

/-! ### Section 1: `Fam` and the Free Coproduct Completion -/

section FamFreeCompletion

variable (C : Type u) [Category.{v} C]

/-- The free coproduct completion of `C`, realized via `FormalCoproduct.{w} C`. -/
abbrev Fam := FormalCoproduct.{w} C

/-- The singleton-family inclusion `C ⥤ Fam.{w} C`. -/
abbrev famSingle : C ⥤ Fam.{w} C := FormalCoproduct.incl C

variable {C} in
/-- Tautological cofan exhibiting `X : Fam.{w} C` as the coproduct of its singleton components. -/
@[expose, reducible] def famSelfCofan (X : Fam.{w} C) :
    Cofan (fun i : X.I ↦ (famSingle.{w} C).obj (X.obj i)) :=
  Cofan.mk X (fun i ↦ FormalCoproduct.Hom.fromIncl i (𝟙 (X.obj i)))

variable {C} in
/-- `famSelfCofan X` is a colimit cocone in `Fam.{w} C`. -/
def famSelfCofanIsColimit (X : Fam.{w} C) : IsColimit (famSelfCofan X) :=
  IsColimit.ofIsoColimit (FormalCoproduct.isColimitCofan X.I X.toFun)
    (Cofan.ext (FormalCoproduct.cofanPtIsoSelf X)
      (fun i ↦ FormalCoproduct.inj_comp_cofanPtIsoSelf_hom X i))

/-- `Fam.{w} C` admits all `w`-indexed coproducts. -/
lemma famHasCoproducts : HasCoproducts.{w} (Fam.{w} C) := inferInstance

/-- `FormalCoproduct.cofan` is a colimit cofan in `Fam.{w} C`. -/
def famCofanIsColimit (𝒜 : Type w) (f : 𝒜 → Fam.{w} C) :
    IsColimit (FormalCoproduct.cofan 𝒜 f) :=
  FormalCoproduct.isColimitCofan 𝒜 f

variable (D : Type u₁) [Category.{v₁} D] [HasCoproducts.{w} D]

/-- Restricting `(FormalCoproduct.eval C D).obj F` along `famSingle C` recovers `F`. -/
noncomputable def famEvalCompSingleIsoId :
    FormalCoproduct.eval.{w} C D ⋙ (whiskeringLeft _ _ D).obj (famSingle.{w} C) ≅
      Functor.id (C ⥤ D) :=
  FormalCoproduct.evalCompInclIsoId C D

variable {C D} in
/-- Natural isomorphism `(FormalCoproduct.eval C D).obj (famSingle C ⋙ G) ≅ G` when `G` preserves
`w`-indexed coproducts. -/
noncomputable def famEvalRestrictIso (G : Fam.{w} C ⥤ D)
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] :
    (FormalCoproduct.eval.{w} C D).obj (famSingle.{w} C ⋙ G) ≅ G :=
  NatIso.ofComponents
    (fun X ↦ IsColimit.coconePointUniqueUpToIso
      (coproductIsCoproduct ((famSingle.{w} C ⋙ G).obj ∘ X.obj))
      (isColimitCofanMkObjOfIsColimit G _ _ (famSelfCofanIsColimit X)))
    (fun {X Y} f ↦ Limits.Sigma.hom_ext _ _ (fun i ↦ by
      have hX := IsColimit.comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct ((famSingle.{w} C ⋙ G).obj ∘ X.obj))
        (isColimitCofanMkObjOfIsColimit G _ _ (famSelfCofanIsColimit X)) ⟨i⟩
      have hY := IsColimit.comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct ((famSingle.{w} C ⋙ G).obj ∘ Y.obj))
        (isColimitCofanMkObjOfIsColimit G _ _ (famSelfCofanIsColimit Y)) ⟨f.f i⟩
      have hnat := G.congr_map
        (show FormalCoproduct.Hom.fromIncl i (𝟙 (X.obj i)) ≫ f =
          (famSingle.{w} C).map (f.φ i) ≫ FormalCoproduct.Hom.fromIncl (f.f i) (𝟙 (Y.obj (f.f i)))
        from FormalCoproduct.hom_ext rfl fun ⟨⟩ ↦ by
          change (𝟙 (X.obj i) ≫ f.φ i) ≫ 𝟙 (Y.obj (f.f i)) = f.φ i ≫ 𝟙 (Y.obj (f.f i))
          rw [Category.id_comp])
      change Limits.Sigma.ι ((famSingle.{w} C ⋙ G).obj ∘ X.obj) i ≫
          (Limits.Sigma.desc fun j ↦
            G.map ((famSingle.{w} C).map (f.φ j)) ≫
              Limits.Sigma.ι ((famSingle.{w} C ⋙ G).obj ∘ Y.obj) (f.f j)) ≫ _ =
        Limits.Sigma.ι ((famSingle.{w} C ⋙ G).obj ∘ X.obj) i ≫ _ ≫ G.map f
      rw [Limits.Sigma.ι_comp_desc_assoc, Category.assoc]
      erw [hY, reassoc_of% hX]
      change G.map ((famSingle.{w} C).map (f.φ i)) ≫ G.map ((famSelfCofan Y).inj (f.f i)) =
        G.map ((famSelfCofan X).inj i) ≫ G.map f
      rw [← G.map_comp, ← G.map_comp]
      exact hnat.symm))

variable {C D} in
/-- Compatibility of `famEvalRestrictIso G` with coproduct injections. -/
@[reassoc]
lemma famEvalRestrictIso_ι_hom (G : Fam.{w} C ⥤ D)
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] (X : Fam.{w} C) (i : X.I) :
    Limits.Sigma.ι ((famSingle.{w} C ⋙ G).obj ∘ X.obj) i ≫
      (famEvalRestrictIso G).hom.app X = G.map ((famSelfCofan X).inj i) := by
  dsimp [famEvalRestrictIso]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct ((famSingle.{w} C ⋙ G).obj ∘ X.obj))
    (isColimitCofanMkObjOfIsColimit G _ _ (famSelfCofanIsColimit X)) ⟨i⟩

/-- Free coproduct completion universal property. -/
noncomputable def famUniversalEquiv :
    (C ⥤ D) ≌ ObjectProperty.FullSubcategory
      (fun G : Fam.{w} C ⥤ D ↦ ∀ J : Type w, PreservesColimitsOfShape (Discrete J) G) where
  functor := ObjectProperty.lift _ (FormalCoproduct.eval.{w} C D) (fun _ _ ↦ inferInstance)
  inverse := ObjectProperty.ι _ ⋙ (whiskeringLeft _ _ D).obj (famSingle.{w} C)
  unitIso := (famEvalCompSingleIsoId C D).symm
  counitIso := NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _ (by have := G.property; exact famEvalRestrictIso G.obj))
    (fun {G H} α ↦ by
      ext X; have := G.property; have := H.property
      change ((FormalCoproduct.eval.{w} C D).map ((famSingle.{w} C).whiskerLeft α.hom)).app X ≫
          (famEvalRestrictIso H.obj).hom.app X =
        (famEvalRestrictIso G.obj).hom.app X ≫ α.hom.app X
      rw [FormalCoproduct.eval_map_app]
      refine Limits.Sigma.hom_ext _ _ (fun i ↦ ?_)
      erw [Limits.Sigma.ι_map_assoc, famEvalRestrictIso_ι_hom, ← Category.assoc,
        famEvalRestrictIso_ι_hom]
      exact (α.hom.naturality ((famSelfCofan X).inj i)).symm)
  functor_unitIso_comp F := by
    ext X
    change ((FormalCoproduct.eval.{w} C D).map
        ((famEvalCompSingleIsoId C D).symm.hom.app F)).app X ≫
        (famEvalRestrictIso ((FormalCoproduct.eval.{w} C D).obj F)).hom.app X = 𝟙 _
    rw [FormalCoproduct.eval_map_app]
    refine Limits.Sigma.hom_ext _ _ (fun i ↦ ?_)
    erw [Limits.Sigma.ι_map_assoc, famEvalRestrictIso_ι_hom]
    have hstep := Limits.Sigma.ι_comp_desc
      (fun j : ((FormalCoproduct.incl.{w} C).obj (X.obj i)).I ↦
        F.map (((famSelfCofan X).inj i).φ j) ≫
          Limits.Sigma.ι (F.obj ∘ X.obj) (((famSelfCofan X).inj i).f j)) PUnit.unit
    exact hstep.trans (by
      change F.map (𝟙 (X.obj i)) ≫ Limits.Sigma.ι (F.obj ∘ X.obj) i =
        Limits.Sigma.ι (F.obj ∘ X.obj) i ≫ 𝟙 _
      rw [F.map_id, Category.id_comp, Category.comp_id])

end FamFreeCompletion

/-! ### Section 2: `FinFam`, `FamOp`, `FinFamOp`, and Universal Properties -/

section FinFamAndOp

variable (C : Type u) [Category.{v} C]

/-- Object predicate on `Fam.{w} C` selecting families with finite indexing sets. -/
@[expose, reducible] def finFamObjProp : ObjectProperty (Fam.{w} C) := fun X ↦ Finite X.I

/-- The category `FinFam.{w} C` of finite families of objects in `C`. -/
abbrev FinFam := (finFamObjProp.{w} C).FullSubcategory

/-- Full inclusion `FinFam.{w} C ⥤ Fam.{w} C`. -/
abbrev finFamInclusion : FinFam.{w} C ⥤ Fam.{w} C := (finFamObjProp.{w} C).ι

scoped instance instFiniteFinFamI {C : Type u} [Category.{v} C] (X : FinFam.{w} C) :
    Finite X.obj.I := X.property

variable {C} in
/-- Construct an object of `FinFam.{w} C` from a finite indexing type and object family. -/
abbrev FinFam.mk (I : Type w) [Finite I] (obj : I → C) : FinFam.{w} C :=
  ⟨⟨I, obj⟩, (inferInstance : Finite I)⟩

/-- Singleton embedding `C ⥤ FinFam.{w} C`. -/
@[expose, reducible, simps] def finFamSingle : C ⥤ FinFam.{w} C where
  obj X := FinFam.mk PUnit (fun _ ↦ X)
  map f := ObjectProperty.homMk ⟨fun _ ↦ PUnit.unit, fun _ ↦ f⟩

variable {C} in
/-- Explicit cofan in `FinFam.{w} C` for a finite family `f : 𝒜 → FinFam.{w} C`. -/
@[expose, reducible] def finFamCofan (𝒜 : Type) [Finite 𝒜] (f : 𝒜 → FinFam.{w} C) : Cofan f :=
  Cofan.mk (FinFam.mk ((i : 𝒜) × (f i).obj.I) (fun p ↦ (f p.1).obj.obj p.2))
    (fun i ↦ ObjectProperty.homMk ⟨fun x ↦ ⟨i, x⟩, fun x ↦ 𝟙 ((f i).obj.obj x)⟩)

variable {C} in
/-- `finFamCofan 𝒜 f` is a colimit cocone in `FinFam.{w} C`. -/
def finFamCofanIsColimit (𝒜 : Type) [Finite 𝒜] (f : 𝒜 → FinFam.{w} C) :
    IsColimit (finFamCofan 𝒜 f) :=
  Cofan.IsColimit.mk (finFamCofan 𝒜 f)
    (fun s ↦ ObjectProperty.homMk ⟨fun p ↦ (s.inj p.1).hom.f p.2, fun p ↦ (s.inj p.1).hom.φ p.2⟩)
    (fun s i ↦ ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext rfl fun x ↦ by
      change (𝟙 _ ≫ (s.inj i).hom.φ x) ≫ _ = (s.inj i).hom.φ x; simp))
    (fun s m hm ↦ ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext
      (funext fun ⟨i, x⟩ ↦ congrArg (fun k ↦ k.hom.f x) (hm i)) fun ⟨i, x⟩ ↦ by
        have h := ((FormalCoproduct.hom_ext_iff _ _).mp
          (congrArg InducedCategory.Hom.hom (hm i))).2 x
        simpa [FormalCoproduct.category] using h))

instance instHasFiniteCoproductsFinFam : HasFiniteCoproducts (FinFam.{w} C) where
  out n :=
    { has_colimit := fun F ↦ HasColimit.mk
        ⟨(Cocone.precompose Discrete.natIsoFunctor.hom).obj
          (finFamCofan (Fin n) (fun j ↦ F.obj ⟨j⟩)),
          (IsColimit.precomposeHomEquiv _ _).symm (finFamCofanIsColimit _ _)⟩ }

variable {C} in
/-- Tautological cofan exhibiting `X : FinFam.{w} C` as the finite coproduct of singletons. -/
@[expose, reducible] def finFamSelfCofan (X : FinFam.{w} C) :
    Cofan (fun i : X.obj.I ↦ (finFamSingle.{w} C).obj (X.obj.obj i)) :=
  Cofan.mk X (fun i ↦ ObjectProperty.homMk (⟨fun _ ↦ i, fun _ ↦ 𝟙 (X.obj.obj i)⟩ :
    ((finFamSingle.{w} C).obj (X.obj.obj i)).obj ⟶ X.obj))

variable {C} in
/-- `finFamSelfCofan X` is a colimit cocone in `FinFam.{w} C`. -/
def finFamSelfCofanIsColimit (X : FinFam.{w} C) : IsColimit (finFamSelfCofan X) :=
  Cofan.IsColimit.mk (finFamSelfCofan X)
    (fun s ↦ ObjectProperty.homMk
      ⟨fun i ↦ (s.inj i).hom.f PUnit.unit, fun i ↦ (s.inj i).hom.φ PUnit.unit⟩)
    (fun s i ↦ ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext rfl fun ⟨⟩ ↦ by
      change (𝟙 (X.obj.obj i) ≫ (s.inj i).hom.φ PUnit.unit) ≫ 𝟙 _ = (s.inj i).hom.φ PUnit.unit
      rw [Category.id_comp, Category.comp_id]))
    (fun s m hm ↦ ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext
      (funext fun i ↦ congrArg (fun k ↦ k.hom.f PUnit.unit) (hm i)) fun i ↦ by
        have h := ((FormalCoproduct.hom_ext_iff _ _).mp
          (congrArg InducedCategory.Hom.hom (hm i))).2 PUnit.unit
        change (𝟙 (X.obj.obj i) ≫ m.hom.φ _) ≫ _ = (s.inj i).hom.φ PUnit.unit at h
        rw [Category.id_comp] at h
        exact h))

section FinFamEval

variable (D : Type u₁) [Category.{v₁} D] [HasFiniteCoproducts D]

/-- Extension functor `(C ⥤ D) ⥤ (FinFam.{w} C ⥤ D)` via finite coproducts. -/
@[expose, simps] noncomputable def finFamEval : (C ⥤ D) ⥤ (FinFam.{w} C ⥤ D) where
  obj F :=
    { obj X := ∐ (F.obj ∘ X.obj.obj)
      map {X Y} f := Limits.Sigma.desc fun i ↦
        F.map (f.hom.φ i) ≫ Limits.Sigma.ι (F.obj ∘ Y.obj.obj) (f.hom.f i)
      map_id X := Limits.Sigma.hom_ext _ _ (fun i ↦ by simp)
      map_comp {X Y Z} f g := Limits.Sigma.hom_ext _ _ (fun i ↦ by simp) }
  map {F G} α :=
    { app X := Limits.Sigma.map fun i ↦ α.app (X.obj.obj i)
      naturality {X Y} f := Limits.Sigma.hom_ext _ _ (fun i ↦ by simp [α.naturality_assoc]) }

instance instPreservesFiniteCoproductsFinFamEval (F : C ⥤ D) :
    PreservesFiniteCoproducts ((finFamEval.{w} C D).obj F) where
  preserves n :=
    let _ : ∀ f : Fin n → FinFam.{w} C,
        PreservesColimit (Discrete.functor f) ((finFamEval.{w} C D).obj F) := fun f ↦
      ⟨fun {c} hc ↦ ⟨by
        have hcol :
            IsColimit (((finFamEval.{w} C D).obj F).mapCocone (finFamCofan (Fin n) f)) :=
          { desc := fun s ↦ Limits.Sigma.desc fun (p : (i : Fin n) × (f i).obj.I) ↦
              Limits.Sigma.ι (F.obj ∘ (f p.1).obj.obj) p.2 ≫ s.ι.app ⟨p.1⟩
            fac := fun s ⟨i⟩ ↦ Limits.Sigma.hom_ext _ _ (fun j ↦ by
              dsimp [finFamEval, finFamCofan]; simp)
            uniq := fun s m hm ↦ Limits.Sigma.hom_ext _ _ (fun ⟨i, j⟩ ↦ by
              have hij := congrArg
                (fun k ↦ Limits.Sigma.ι (F.obj ∘ (f i).obj.obj) j ≫ k) (hm ⟨i⟩)
              dsimp at hij ⊢; erw [Limits.Sigma.ι_comp_desc_assoc] at hij
              simpa [finFamEval, finFamCofan] using hij) }
        exact IsColimit.ofIsoColimit hcol
          ((Cocone.functoriality _ _).mapIso ((finFamCofanIsColimit (Fin n) f).uniqueUpToIso hc))⟩⟩
    preservesColimitsOfShape_of_discrete _

/-- Restricting `(finFamEval C D).obj F` along `finFamSingle C` recovers `F`. -/
noncomputable def finFamEvalCompSingleIsoId :
    finFamEval.{w} C D ⋙ (whiskeringLeft _ _ D).obj (finFamSingle.{w} C) ≅
      Functor.id (C ⥤ D) :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun X ↦ ⟨Limits.Sigma.desc fun _ ↦ 𝟙 (F.obj X),
        Limits.Sigma.ι (F.obj ∘ ((finFamSingle.{w} C).obj X).obj.obj) PUnit.unit,
        Limits.Sigma.hom_ext _ _ (fun ⟨⟩ ↦ by
          erw [Limits.Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]),
        Limits.Sigma.ι_comp_desc _ _⟩)
      (fun {X Y} f ↦ Limits.Sigma.hom_ext _ _ (fun ⟨⟩ ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, whiskeringLeft_obj_obj,
          whiskeringLeft_obj_map, finFamEval_obj_map, Functor.id_map]
        erw [Limits.Sigma.ι_comp_desc_assoc, Category.assoc, Limits.Sigma.ι_comp_desc,
          Limits.Sigma.ι_comp_desc_assoc]
        change F.map f ≫ 𝟙 (F.obj Y) = 𝟙 (F.obj X) ≫ F.map f
        rw [Category.comp_id, Category.id_comp])))
    (fun {F G} α ↦ by
      ext X
      refine Limits.Sigma.hom_ext _ _ (fun ⟨⟩ ↦ ?_)
      change Limits.Sigma.ι (F.obj ∘ ((finFamSingle.{w} C).obj X).obj.obj) PUnit.unit ≫
          (Limits.Sigma.map fun i ↦ α.app (((finFamSingle.{w} C).obj X).obj.obj i)) ≫
          (Limits.Sigma.desc fun _ ↦ 𝟙 (G.obj X)) =
        Limits.Sigma.ι (F.obj ∘ ((finFamSingle.{w} C).obj X).obj.obj) PUnit.unit ≫
          (Limits.Sigma.desc fun _ ↦ 𝟙 (F.obj X)) ≫ α.app X
      rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc_assoc]
      dsimp [finFamSingle]
      rw [Category.comp_id, Category.id_comp])

variable {C D} in
/-- Natural isomorphism `(finFamEval C D).obj (finFamSingle C ⋙ G) ≅ G` when `G` preserves
finite coproducts. -/
noncomputable def finFamEvalRestrictIso (G : FinFam.{w} C ⥤ D) [PreservesFiniteCoproducts G] :
    (finFamEval.{w} C D).obj (finFamSingle.{w} C ⋙ G) ≅ G :=
  NatIso.ofComponents
    (fun X ↦ IsColimit.coconePointUniqueUpToIso
      (coproductIsCoproduct ((finFamSingle.{w} C ⋙ G).obj ∘ X.obj.obj))
      (isColimitCofanMkObjOfIsColimit G _ _ (finFamSelfCofanIsColimit X)))
    (fun {X Y} f ↦ Limits.Sigma.hom_ext _ _ (fun i ↦ by
      have hX := IsColimit.comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct ((finFamSingle.{w} C ⋙ G).obj ∘ X.obj.obj))
        (isColimitCofanMkObjOfIsColimit G _ _ (finFamSelfCofanIsColimit X)) ⟨i⟩
      have hY := IsColimit.comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct ((finFamSingle.{w} C ⋙ G).obj ∘ Y.obj.obj))
        (isColimitCofanMkObjOfIsColimit G _ _ (finFamSelfCofanIsColimit Y)) ⟨f.hom.f i⟩
      have hnat := G.congr_map
        (show ((finFamSelfCofan X).inj i) ≫ f =
          (finFamSingle.{w} C).map (f.hom.φ i) ≫ ((finFamSelfCofan Y).inj (f.hom.f i))
        from ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext rfl fun x ↦ by
          rcases x with ⟨⟩
          change (𝟙 (X.obj.obj i) ≫ f.hom.φ i) ≫ 𝟙 (Y.obj.obj (f.hom.f i)) =
            f.hom.φ i ≫ 𝟙 (Y.obj.obj (f.hom.f i))
          rw [Category.id_comp]))
      change Limits.Sigma.ι ((finFamSingle.{w} C ⋙ G).obj ∘ X.obj.obj) i ≫
          (Limits.Sigma.desc fun j ↦
            G.map ((finFamSingle.{w} C).map (f.hom.φ j)) ≫
              Limits.Sigma.ι ((finFamSingle.{w} C ⋙ G).obj ∘ Y.obj.obj) (f.hom.f j)) ≫ _ =
        Limits.Sigma.ι ((finFamSingle.{w} C ⋙ G).obj ∘ X.obj.obj) i ≫ _ ≫ G.map f
      rw [Limits.Sigma.ι_comp_desc_assoc, Category.assoc]
      erw [hY, reassoc_of% hX]
      change G.map ((finFamSingle.{w} C).map (f.hom.φ i)) ≫
          G.map ((finFamSelfCofan Y).inj (f.hom.f i)) =
        G.map ((finFamSelfCofan X).inj i) ≫ G.map f
      rw [← G.map_comp, ← G.map_comp]
      exact hnat.symm))

variable {C D} in
/-- Compatibility of `finFamEvalRestrictIso G` with finite coproduct injections. -/
@[reassoc]
lemma finFamEvalRestrictIso_ι_hom (G : FinFam.{w} C ⥤ D) [PreservesFiniteCoproducts G]
    (X : FinFam.{w} C) (i : X.obj.I) :
    Limits.Sigma.ι ((finFamSingle.{w} C ⋙ G).obj ∘ X.obj.obj) i ≫
      (finFamEvalRestrictIso G).hom.app X = G.map ((finFamSelfCofan X).inj i) := by
  dsimp [finFamEvalRestrictIso]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct ((finFamSingle.{w} C ⋙ G).obj ∘ X.obj.obj))
    (isColimitCofanMkObjOfIsColimit G _ _ (finFamSelfCofanIsColimit X)) ⟨i⟩

/-- Free finite coproduct completion universal property. -/
noncomputable def finFamUniversalEquiv :
    (C ⥤ D) ≌ ObjectProperty.FullSubcategory
      (fun G : FinFam.{w} C ⥤ D ↦ PreservesFiniteCoproducts G) where
  functor := ObjectProperty.lift _ (finFamEval.{w} C D) (fun _ ↦ inferInstance)
  inverse := ObjectProperty.ι _ ⋙ (whiskeringLeft _ _ D).obj (finFamSingle.{w} C)
  unitIso := (finFamEvalCompSingleIsoId C D).symm
  counitIso := NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _ (by have := G.property; exact finFamEvalRestrictIso G.obj))
    (fun {G H} α ↦ by
      ext X; have := G.property; have := H.property
      change ((finFamEval.{w} C D).map ((finFamSingle.{w} C).whiskerLeft α.hom)).app X ≫
          (finFamEvalRestrictIso H.obj).hom.app X =
        (finFamEvalRestrictIso G.obj).hom.app X ≫ α.hom.app X
      rw [finFamEval_map_app]
      refine Limits.Sigma.hom_ext _ _ (fun i ↦ ?_)
      erw [Limits.Sigma.ι_map_assoc, finFamEvalRestrictIso_ι_hom, ← Category.assoc,
        finFamEvalRestrictIso_ι_hom]
      exact (α.hom.naturality ((finFamSelfCofan X).inj i)).symm)
  functor_unitIso_comp F := by
    ext X
    change ((finFamEval.{w} C D).map ((finFamEvalCompSingleIsoId C D).symm.hom.app F)).app X ≫
        (finFamEvalRestrictIso ((finFamEval.{w} C D).obj F)).hom.app X = 𝟙 _
    rw [finFamEval_map_app]
    refine Limits.Sigma.hom_ext _ _ (fun i ↦ ?_)
    erw [Limits.Sigma.ι_map_assoc, finFamEvalRestrictIso_ι_hom]
    have hstep := Limits.Sigma.ι_comp_desc
      (fun k : ((finFamSingle.{w} C).obj (X.obj.obj i)).obj.I ↦
        F.map (((finFamSelfCofan X).inj i).hom.φ k) ≫
          Limits.Sigma.ι (F.obj ∘ X.obj.obj) (((finFamSelfCofan X).inj i).hom.f k)) PUnit.unit
    exact hstep.trans (by
      change F.map (𝟙 (X.obj.obj i)) ≫ Limits.Sigma.ι (F.obj ∘ X.obj.obj) i =
        Limits.Sigma.ι (F.obj ∘ X.obj.obj) i ≫ 𝟙 _
      rw [F.map_id, Category.id_comp, Category.comp_id])

end FinFamEval

/-- The free product completion `(Fam.{w} Cᵒᵖ)ᵒᵖ`. -/
abbrev FamOp := (Fam.{w} Cᵒᵖ)ᵒᵖ

/-- The free finite product completion `(FinFam.{w} Cᵒᵖ)ᵒᵖ`. -/
abbrev FinFamOp := (FinFam.{w} Cᵒᵖ)ᵒᵖ

scoped instance instFiniteFinFamOpI {C : Type u} [Category.{v} C] (X : FinFamOp.{w} C) :
    Finite X.unop.obj.I := X.unop.property

/-- Singleton embedding `C ⥤ FamOp.{w} C`. -/
@[expose, simps] def famOpSingle : C ⥤ FamOp.{w} C where
  obj X := op ((famSingle.{w} Cᵒᵖ).obj (op X))
  map f := ((famSingle.{w} Cᵒᵖ).map f.op).op

/-- Singleton embedding `C ⥤ FinFamOp.{w} C`. -/
@[expose, simps] def finFamOpSingle : C ⥤ FinFamOp.{w} C where
  obj X := op ((finFamSingle.{w} Cᵒᵖ).obj (op X))
  map f := ((finFamSingle.{w} Cᵒᵖ).map f.op).op

variable {C} in
/-- The `i`-th canonical projection morphism in `FamOp.{w} C`. -/
@[expose] def famOpProj (X : FamOp.{w} C) (i : X.unop.I) :
    X ⟶ (famOpSingle.{w} C).obj (X.unop.obj i).unop :=
  (FormalCoproduct.Hom.fromIncl i (𝟙 (X.unop.obj i))).op

variable {C} in
/-- The `i`-th canonical projection morphism in `FinFamOp.{w} C`. -/
@[expose] def finFamOpProj (X : FinFamOp.{w} C) (i : X.unop.obj.I) :
    X ⟶ (finFamOpSingle.{w} C).obj (X.unop.obj.obj i).unop :=
  (ObjectProperty.homMk (FormalCoproduct.Hom.fromIncl i (𝟙 (X.unop.obj.obj i)))).op

variable {C} in
/-- Tautological fan exhibiting `X : FamOp.{w} C` as the product of its singleton components. -/
@[expose] def famOpSelfFan (X : FamOp.{w} C) :
    Fan (fun i : X.unop.I ↦ (famOpSingle.{w} C).obj (X.unop.obj i).unop) :=
  Fan.mk X (famOpProj X)

variable {C} in
/-- `famOpSelfFan X` is a limit cone in `FamOp.{w} C`. -/
noncomputable def famOpSelfFanIsLimit (X : FamOp.{w} C) : IsLimit (famOpSelfFan X) :=
  Cofan.IsColimit.op (famSelfCofanIsColimit X.unop)

variable {C} in
/-- Tautological fan exhibiting `X : FinFamOp.{w} C` as the finite product of singletons. -/
@[expose] def finFamOpSelfFan (X : FinFamOp.{w} C) :
    Fan (fun i : X.unop.obj.I ↦ (finFamOpSingle.{w} C).obj (X.unop.obj.obj i).unop) :=
  Fan.mk X (finFamOpProj X)

variable {C} in
/-- `finFamOpSelfFan X` is a limit cone in `FinFamOp.{w} C`. -/
noncomputable def finFamOpSelfFanIsLimit (X : FinFamOp.{w} C) : IsLimit (finFamOpSelfFan X) :=
  Cofan.IsColimit.op (finFamSelfCofanIsColimit X.unop)

/-- `FamOp.{w} C` admits all `w`-indexed products. -/
lemma famOpHasProducts : HasProducts.{w} (FamOp.{w} C) := inferInstance

/-- `FinFamOp.{w} C` admits all finite products. -/
lemma finFamOpHasFiniteProducts : HasFiniteProducts (FinFamOp.{w} C) := inferInstance

/-- Transport a universal property equivalence to the dual completion via `leftOp`/`rightOp`. -/
noncomputable def dualUniversalEquiv
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    {A : Type u₂} [Category.{v₂} A]
    (P : ObjectProperty (A ⥤ Dᵒᵖ)) (Q : ObjectProperty (Aᵒᵖ ⥤ D))
    (hPQ : ∀ F, P F → Q F.leftOp) (hQP : ∀ G, Q G → P G.rightOp)
    (e : (Cᵒᵖ ⥤ Dᵒᵖ) ≌ ObjectProperty.FullSubcategory P) :
    (C ⥤ D) ≌ ObjectProperty.FullSubcategory Q :=
  (opOpEquivalence (C ⥤ D)).symm.trans <| (Functor.opUnopEquiv C D).op.trans <| e.op.trans
    { functor :=
        { obj X := ⟨X.unop.obj.leftOp, hPQ _ X.unop.property⟩
          map f := ObjectProperty.homMk (NatTrans.leftOp f.unop.hom) }
      inverse :=
        { obj Y := op ⟨Y.obj.rightOp, hQP _ Y.property⟩
          map g := Quiver.Hom.op (ObjectProperty.homMk (NatTrans.rightOp g.hom)) }
      unitIso := NatIso.ofComponents
        (fun X ↦ (ObjectProperty.isoMk _ (Functor.leftOpRightOpIso X.unop.obj)).op)
        (fun f ↦ Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (by ext; simp)))
      counitIso := NatIso.ofComponents
        (fun Y ↦ ObjectProperty.isoMk _ (Functor.rightOpLeftOpIso Y.obj))
        (fun g ↦ ObjectProperty.hom_ext _ (by ext; simp))
      functor_unitIso_comp X := ObjectProperty.hom_ext _ (by ext; simp) }

/-- Free product completion universal property via duality. -/
noncomputable def famOpUniversalEquiv (D : Type u₁) [Category.{v₁} D] [HasProducts.{w} D] :
    (C ⥤ D) ≌ ObjectProperty.FullSubcategory
      (fun G : FamOp.{w} C ⥤ D ↦ ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G) :=
  dualUniversalEquiv _ _
    (fun F hF J ↦ by
      have := hF J; have := preservesColimitsOfShape_of_equiv (Discrete.opposite J).symm F
      exact preservesLimitsOfShape_leftOp (Discrete J) F)
    (fun G hG J ↦ by
      have := hG J; have := preservesLimitsOfShape_of_equiv (Discrete.opposite J).symm G
      exact preservesColimitsOfShape_rightOp (Discrete J) G)
    (famUniversalEquiv.{w} Cᵒᵖ Dᵒᵖ)

/-- Free finite product completion universal property via duality. -/
noncomputable def finFamOpUniversalEquiv (D : Type u₁) [Category.{v₁} D] [HasFiniteProducts D] :
    (C ⥤ D) ≌ ObjectProperty.FullSubcategory
      (fun G : FinFamOp.{w} C ⥤ D ↦ PreservesFiniteProducts G) :=
  dualUniversalEquiv _ _
    (fun F hF ↦ @preservesFiniteProducts_leftOp _ _ _ _ F hF)
    (fun G hG ↦ @preservesFiniteCoproducts_rightOp _ _ _ _ G hG)
    (finFamUniversalEquiv.{w} Cᵒᵖ Dᵒᵖ)

end FinFamAndOp

/-! ### Section 3: Bijective, Canonical-Index, and Ordered Variations -/

section FinFamVariants

/-- Construct a categorical equivalence from a fully faithful functor and essential surjectivity
witnesses. -/
@[expose] noncomputable def equivOfFullyFaithful {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B) (ff : F.FullyFaithful)
    (h : ∀ Y : B, Σ X : A, F.obj X ≅ Y) : A ≌ B where
  functor := F
  inverse :=
    { obj Y := (h Y).1
      map g := ff.preimage ((h _).2.hom ≫ g ≫ (h _).2.inv)
      map_id Y := by simp [ff.preimage_id]
      map_comp f g := by apply ff.map_injective; simp }
  unitIso := NatIso.ofComponents (fun X ↦ ff.preimageIso ((h (F.obj X)).2.symm))
    (fun f ↦ by apply ff.map_injective; simp)
  counitIso := NatIso.ofComponents (fun Y ↦ (h Y).2) (fun g ↦ by simp)
  functor_unitIso_comp X := by simp

variable (C : Type u) [Category.{v} C]

/-- Morphism property on `FinFam.{w} C` selecting morphisms whose indexing map is bijective. -/
@[expose] def finFamBijective : MorphismProperty (FinFam.{w} C) :=
  fun _ _ f ↦ Function.Bijective f.hom.f

instance instIsMultiplicativeFinFamBijective : (finFamBijective.{w} C).IsMultiplicative where
  id_mem _ := Function.bijective_id
  comp_mem _ _ hf hg := hg.comp hf

/-- Wide subcategory `FinFamIso.{w} C` of finite families with bijective index maps. -/
abbrev FinFamIso := WideSubcategory (finFamBijective.{w} C)

/-- Morphisms in `FinFamIso.{w} C`. -/
abbrev FinFamIso.Hom {C : Type u} [Category.{v} C] (X Y : FinFamIso.{w} C) := X ⟶ Y

/-- Faithful inclusion `FinFamIso.{w} C ⥤ FinFam.{w} C`. -/
abbrev finFamIsoInclusion : FinFamIso.{w} C ⥤ FinFam.{w} C :=
  wideSubcategoryInclusion (finFamBijective.{w} C)

/-- Singleton embedding `C ⥤ FinFamIso.{w} C`. -/
@[expose, simps] def finFamIsoSingle : C ⥤ FinFamIso.{w} C where
  obj X := ⟨(finFamSingle.{w} C).obj X⟩
  map f := ⟨(finFamSingle.{w} C).map f, Function.bijective_id⟩

/-- Canonical finite family on `{0, ..., len - 1}` with arbitrary functions on indices. -/
@[ext] structure FinFamFunEq where
  /-- Length of the canonical finite indexing set `Fin len`. -/ len : ℕ
  /-- Object family indexed by `Fin len`. -/ obj : Fin len → C

namespace FinFamFunEq

variable {C}

/-- Morphisms in `FinFamFunEq C` consist of `f : Fin X.len → Fin Y.len` and components. -/
structure Hom (X Y : FinFamFunEq C) where
  /-- Function on canonical finite index sets. -/ f : Fin X.len → Fin Y.len
  /-- Component morphism at each index. -/ φ : ∀ i : Fin X.len, X.obj i ⟶ Y.obj (f i)

instance instCategory : Category.{v} (FinFamFunEq C) where
  Hom := Hom
  id X := ⟨id, fun _ ↦ 𝟙 _⟩
  comp α β := ⟨β.f ∘ α.f, fun i ↦ α.φ i ≫ β.φ (α.f i)⟩

omit [Category.{v, u} C] in
lemma ext' {X Y : FinFamFunEq C} (h₁ : X.len = Y.len)
    (h₂ : ∀ i : Fin X.len, X.obj i = Y.obj (Fin.cast h₁ i)) : X = Y := by
  cases X; cases Y; dsimp at h₁ h₂; subst h₁; congr; funext i; exact h₂ i

@[ext (iff := false)]
lemma hom_ext {X Y : FinFamFunEq C} {α β : X ⟶ Y} (h₁ : α.f = β.f)
    (h₂ : ∀ i : Fin X.len, α.φ i ≫ eqToHom (by rw [h₁]) = β.φ i) : α = β := by
  obtain ⟨f, φ⟩ := α; obtain ⟨g, ψ⟩ := β; obtain rfl : f = g := h₁
  obtain rfl : φ = ψ := funext fun i ↦ by simpa using h₂ i
  rfl

lemma hom_hext {X Y : FinFamFunEq C} {α β : X ⟶ Y} (h₁ : α.f = β.f)
    (h₂ : ∀ i : Fin X.len, α.φ i ≍ β.φ i) : α = β :=
  hom_ext h₁ (fun i ↦ by
    have := (conj_eqToHom_iff_heq' (β.φ i) (α.φ i) rfl (by rw [h₁])).mpr (h₂ i).symm
    simpa using this.symm)

@[simp] lemma id_f (X : FinFamFunEq C) : (𝟙 X : X ⟶ X).f = id := rfl
@[simp] lemma id_φ (X : FinFamFunEq C) (i : Fin X.len) : (𝟙 X : X ⟶ X).φ i = 𝟙 (X.obj i) := rfl
@[simp] lemma comp_f {X Y Z : FinFamFunEq C} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).f = β.f ∘ α.f := rfl
@[simp] lemma comp_φ {X Y Z : FinFamFunEq C} (α : X ⟶ Y) (β : Y ⟶ Z) (i : Fin X.len) :
    (α ≫ β).φ i = α.φ i ≫ β.φ (α.f i) := rfl
@[simp] lemma eqToHom_f {X Y : FinFamFunEq C} (h : X = Y) (i : Fin X.len) :
    (eqToHom h).f i = Fin.cast (congrArg FinFamFunEq.len h) i := by subst h; rfl
@[simp] lemma eqToHom_φ {X Y : FinFamFunEq C} (h : X = Y) (i : Fin X.len) :
    (eqToHom h).φ i = eqToHom (by subst h; rfl) := by subst h; rfl

end FinFamFunEq

/-- Singleton embedding `C ⥤ FinFamFunEq C`. -/
@[expose, simps] def finFamFunEqSingle : C ⥤ FinFamFunEq C where
  obj X := ⟨1, fun _ ↦ X⟩; map f := ⟨id, fun _ ↦ f⟩

/-- Canonical full and faithful functor `FinFamFunEq C ⥤ FinFam.{w} C`. -/
@[expose, simps] def finFamFunEqToFinFam : FinFamFunEq C ⥤ FinFam.{w} C where
  obj X := FinFam.mk (ULift.{w} (Fin X.len)) (fun i ↦ X.obj i.down)
  map α := ObjectProperty.homMk ⟨fun i ↦ ⟨α.f i.down⟩, fun i ↦ α.φ i.down⟩

/-- `FinFamFunEq C` is equivalent to `FinFam.{w} C`. -/
noncomputable def finFamFunEqEquivFinFam : FinFamFunEq C ≌ FinFam.{w} C :=
  equivOfFullyFaithful (finFamFunEqToFinFam.{w} C)
    { preimage α := ⟨fun i ↦ (α.hom.f ⟨i⟩).down, fun i ↦ α.hom.φ ⟨i⟩⟩
      map_preimage α := ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext
        (funext fun ⟨i⟩ ↦ rfl) fun ⟨i⟩ ↦ by simp [finFamFunEqToFinFam])
      preimage_map α := FinFamFunEq.hom_ext rfl (fun _ ↦ by simp [finFamFunEqToFinFam]) }
    (fun Y ↦
      let p := Finite.exists_equiv_fin Y.obj.I
      let e : Y.obj.I ≃ Fin p.choose := Classical.choice p.choose_spec
      ⟨⟨p.choose, fun i ↦ Y.obj.obj (e.symm i)⟩, ObjectProperty.isoMk _
        (FormalCoproduct.isoOfComponents (Equiv.ulift.trans e.symm) (fun _ ↦ Iso.refl _))⟩)

/-- Opposite canonical-index finite family category `(FinFamFunEq Cᵒᵖ)ᵒᵖ`. -/
abbrev FinFamFunEqOp (C : Type u) := (FinFamFunEq Cᵒᵖ)ᵒᵖ

/-- Singleton embedding `C ⥤ FinFamFunEqOp C`. -/
@[expose, simps] def finFamFunEqOpSingle : C ⥤ FinFamFunEqOp C where
  obj X := op ⟨1, fun _ ↦ op X⟩
  map {X Y} f := Quiver.Hom.op (⟨id, fun _ ↦ f.op⟩ :
    ((finFamFunEqSingle Cᵒᵖ).obj (op Y) ⟶ (finFamFunEqSingle Cᵒᵖ).obj (op X)))

variable {C} in
/-- The `i`-th canonical projection in `FinFamFunEqOp C`. -/
@[expose] def finFamFunEqOpProj (X : FinFamFunEqOp C) (i : Fin X.unop.len) :
    X ⟶ (finFamFunEqOpSingle C).obj (X.unop.obj i).unop :=
  Quiver.Hom.op (⟨fun _ ↦ i, fun _ ↦ 𝟙 (X.unop.obj i)⟩ :
    ((finFamFunEqSingle Cᵒᵖ).obj (X.unop.obj i) ⟶ X.unop))

/-- Morphism property on `FinFamFunEq C` selecting bijective index maps. -/
@[expose] def finFamFunEqBijective : MorphismProperty (FinFamFunEq C) :=
  fun _ _ α ↦ Function.Bijective α.f

instance instIsMultiplicativeFinFamFunEqBijective : (finFamFunEqBijective C).IsMultiplicative where
  id_mem _ := Function.bijective_id
  comp_mem _ _ hf hg := hg.comp hf

/-- Canonical finite family on `{0, ..., len - 1}` with bijective index maps (`FinFam_=`). -/
abbrev FinFamEq := WideSubcategory (finFamFunEqBijective C)

variable {C} in
/-- Equivalence `Fin X.obj.len ≃ Fin Y.obj.len` associated to a morphism in `FinFamEq C`. -/
@[expose] noncomputable def FinFamEq.equiv {X Y : FinFamEq C} (α : X ⟶ Y) :
    Fin X.obj.len ≃ Fin Y.obj.len :=
  Equiv.ofBijective α.hom.f α.property

variable {C} in
/-- Any morphism in `FinFamEq C` forces equality of indexing lengths. -/
lemma FinFamEq.len_eq {X Y : FinFamEq C} (α : X ⟶ Y) : X.obj.len = Y.obj.len := by
  simpa using Fintype.card_congr (FinFamEq.equiv α)

/-- Singleton embedding `C ⥤ FinFamEq C`. -/
@[expose, simps] def finFamEqSingle : C ⥤ FinFamEq C where
  obj X := ⟨(finFamFunEqSingle C).obj X⟩
  map f := ⟨(finFamFunEqSingle C).map f, Function.bijective_id⟩

/-- Canonical faithful inclusion `FinFamEq C ⥤ FinFamFunEq C`. -/
abbrev finFamEqToFinFamFunEq : FinFamEq C ⥤ FinFamFunEq C :=
  wideSubcategoryInclusion (finFamFunEqBijective C)

/-- Canonical full and faithful functor `FinFamEq C ⥤ FinFamIso.{w} C`. -/
@[expose, simps] def finFamEqToFinFamIso : FinFamEq C ⥤ FinFamIso.{w} C where
  obj X := ⟨(finFamFunEqToFinFam.{w} C).obj X.obj⟩
  map α := ⟨(finFamFunEqToFinFam.{w} C).map α.hom,
    Equiv.ulift.symm.bijective.comp (α.property.comp Equiv.ulift.bijective)⟩

/-- `FinFamEq C` is equivalent to `FinFamIso.{w} C`. -/
noncomputable def finFamEqEquivFinFamIso : FinFamEq C ≌ FinFamIso.{w} C :=
  equivOfFullyFaithful (finFamEqToFinFamIso.{w} C)
    { preimage α := ⟨⟨fun i ↦ (α.hom.hom.f ⟨i⟩).down, fun i ↦ α.hom.hom.φ ⟨i⟩⟩,
        Equiv.ulift.bijective.comp (α.property.comp Equiv.ulift.symm.bijective)⟩
      map_preimage α := InducedWideCategory.Hom.ext (ObjectProperty.hom_ext _
        (FormalCoproduct.hom_ext (funext fun ⟨i⟩ ↦ rfl) fun ⟨i⟩ ↦ by
          simp [finFamEqToFinFamIso, finFamFunEqToFinFam]))
      preimage_map α := InducedWideCategory.Hom.ext
        (FinFamFunEq.hom_ext rfl (fun _ ↦ by simp [finFamEqToFinFamIso, finFamFunEqToFinFam])) }
    (fun Y ↦
      let p := Finite.exists_equiv_fin Y.obj.obj.I
      let e : Y.obj.obj.I ≃ Fin p.choose := Classical.choice p.choose_spec
      ⟨⟨⟨p.choose, fun i ↦ Y.obj.obj.obj (e.symm i)⟩⟩, WideSubcategory.isoMk
        (ObjectProperty.isoMk _ (FormalCoproduct.isoOfComponents (Equiv.ulift.trans e.symm)
          (fun _ ↦ Iso.refl _)))
        (Equiv.ulift.trans e.symm).bijective (Equiv.ulift.trans e.symm).symm.bijective⟩)

/-- Finite linearly ordered families with arbitrary index maps (`FinFam_>`). -/
structure FinFamOrdFun where
  /-- Finite indexing type. -/ I : Type w
  /-- Linear order on `I`. -/ linearOrder : LinearOrder I
  /-- Finiteness witness for `I`. -/ finite : Finite I
  /-- Object family indexed by `I`. -/ obj : I → C

/-- Canonical `LinearOrder` instance on `X.I` for `X : FinFamOrdFun C`. -/
scoped instance instLinearOrderFinFamOrdFun {C : Type u} (X : FinFamOrdFun.{w} C) :
    LinearOrder X.I := X.linearOrder

/-- Canonical `Finite` instance on `X.I` for `X : FinFamOrdFun C`. -/
scoped instance instFiniteFinFamOrdFun {C : Type u} (X : FinFamOrdFun.{w} C) :
    Finite X.I := X.finite

namespace FinFamOrdFun

variable {C}

/-- Morphisms in `FinFamOrdFun.{w} C` have arbitrary functions on indexing sets. -/
structure Hom (X Y : FinFamOrdFun.{w} C) where
  /-- Arbitrary function on indexing sets. -/ f : X.I → Y.I
  /-- Component morphisms. -/ φ : ∀ i : X.I, X.obj i ⟶ Y.obj (f i)

instance instCategory : Category.{max w v} (FinFamOrdFun.{w} C) where
  Hom := Hom; id X := ⟨id, fun _ ↦ 𝟙 _⟩
  comp α β := ⟨β.f ∘ α.f, fun i ↦ α.φ i ≫ β.φ (α.f i)⟩

@[ext (iff := false)]
lemma hom_ext {X Y : FinFamOrdFun.{w} C} {α β : X ⟶ Y} (h₁ : α.f = β.f)
    (h₂ : ∀ i : X.I, α.φ i ≫ eqToHom (by rw [h₁]) = β.φ i) : α = β := by
  obtain ⟨f, φ⟩ := α; obtain ⟨g, ψ⟩ := β; obtain rfl : f = g := h₁
  obtain rfl : φ = ψ := funext fun i ↦ by simpa using h₂ i
  rfl

lemma hom_hext {X Y : FinFamOrdFun.{w} C} {α β : X ⟶ Y} (h₁ : α.f = β.f)
    (h₂ : ∀ i : X.I, α.φ i ≍ β.φ i) : α = β :=
  hom_ext h₁ (fun i ↦ by
    have := (conj_eqToHom_iff_heq' (β.φ i) (α.φ i) rfl (by rw [h₁])).mpr (h₂ i).symm
    simpa using this.symm)

@[simp] lemma id_f (X : FinFamOrdFun.{w} C) : (𝟙 X : X ⟶ X).f = id := rfl
@[simp] lemma id_φ (X : FinFamOrdFun.{w} C) (i : X.I) : (𝟙 X : X ⟶ X).φ i = 𝟙 (X.obj i) := rfl
@[simp] lemma comp_f {X Y Z : FinFamOrdFun.{w} C} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).f = β.f ∘ α.f := rfl
@[simp] lemma comp_φ {X Y Z : FinFamOrdFun.{w} C} (α : X ⟶ Y) (β : Y ⟶ Z) (i : X.I) :
    (α ≫ β).φ i = α.φ i ≫ β.φ (α.f i) := rfl

end FinFamOrdFun

/-- Morphism property on `FinFamOrdFun.{w} C` selecting monotone bijections. -/
@[expose] def finFamOrdBijective : MorphismProperty (FinFamOrdFun.{w} C) :=
  fun _ _ α ↦ Function.Bijective α.f ∧ Monotone α.f

instance instIsMultiplicativeFinFamOrdBijective : (finFamOrdBijective.{w} C).IsMultiplicative where
  id_mem _ := ⟨Function.bijective_id, monotone_id⟩
  comp_mem _ _ h₁ h₂ := ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩

/-- Finite linearly ordered family with order-preserving bijections (`FinFam_≅^<`). -/
abbrev FinFamOrdIso := WideSubcategory (finFamOrdBijective.{w} C)

/-- Forgetful functor `FinFamOrdIso.{w} C ⥤ FinFamIso.{w} C`. -/
@[expose, simps] def finFamOrdIsoToFinFamIso : FinFamOrdIso.{w} C ⥤ FinFamIso.{w} C where
  obj X := ⟨FinFam.mk X.obj.I X.obj.obj⟩
  map α := ⟨ObjectProperty.homMk ⟨α.hom.f, α.hom.φ⟩, α.property.1⟩

/-- Morphism property on `FinFamEq C` selecting monotone bijections. -/
@[expose] def finFamEqMonotone : MorphismProperty (FinFamEq C) := fun _ _ α ↦ Monotone α.hom.f

instance instIsMultiplicativeFinFamEqMonotone : (finFamEqMonotone C).IsMultiplicative where
  id_mem _ := monotone_id
  comp_mem _ _ h₁ h₂ := h₂.comp h₁

/-- Canonical finite ordered family on `{0, ..., len - 1}` (`FinFam_=^<`). -/
abbrev FinFamOrdEq := WideSubcategory (finFamEqMonotone C)

/-- Any morphism in `FinFamOrdEq C` forces equality of lengths. -/
lemma finFamOrdEq_len_eq {C : Type u} [Category.{v} C] {X Y : FinFamOrdEq C} (α : X ⟶ Y) :
    X.obj.obj.len = Y.obj.obj.len := FinFamEq.len_eq α.hom

/-- Any monotone bijection `Fin n → Fin m` is `Fin.cast`. -/
lemma finFamOrdEq_f_eq_cast {C : Type u} [Category.{v} C] {X Y : FinFamOrdEq C} (α : X ⟶ Y)
    (i : Fin X.obj.obj.len) : α.hom.hom.f i = Fin.cast (finFamOrdEq_len_eq α) i := by
  classical
  have hst : StrictMono α.hom.hom.f :=
    Monotone.strictMono_of_injective α.property α.hom.property.injective
  let e : Fin X.obj.obj.len ≃ Fin Y.obj.obj.len := FinFamEq.equiv α.hom
  have heq : { z : Fin Y.obj.obj.len // z < α.hom.hom.f i } ≃
      { j : Fin X.obj.obj.len // j < i } :=
    { toFun := fun ⟨z, hz⟩ ↦
        ⟨e.symm z, hst.lt_iff_lt.mp (by
          rw [show α.hom.hom.f (e.symm z) = z from e.apply_symm_apply z]; exact hz)⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨α.hom.hom.f j, hst hj⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.apply_symm_apply z)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.symm_apply_apply j) }
  have hc1 : Fintype.card { z : Fin Y.obj.obj.len // z < α.hom.hom.f i } = (α.hom.hom.f i).1 := by
    rw [← Fintype.card_fin (α.hom.hom.f i).1]
    exact Fintype.card_congr
      ({ toFun := fun ⟨z, hz⟩ ↦ ⟨z.1, hz⟩
         invFun := fun k ↦ ⟨⟨k.1, Nat.lt_trans k.2 (α.hom.hom.f i).2⟩, k.2⟩
         left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } :
        { z : Fin Y.obj.obj.len // z < α.hom.hom.f i } ≃ Fin (α.hom.hom.f i).1)
  have hc2 : Fintype.card { j : Fin X.obj.obj.len // j < i } = i.1 := by
    rw [← Fintype.card_fin i.1]
    exact Fintype.card_congr
      ({ toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, hj⟩
         invFun := fun k ↦ ⟨⟨k.1, Nat.lt_trans k.2 i.2⟩, k.2⟩
         left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } :
        { j : Fin X.obj.obj.len // j < i } ≃ Fin i.1)
  exact Fin.ext (by simp only [Fin.val_cast]; rw [← hc1, ← hc2, Fintype.card_congr heq])

/-- Canonical order isomorphism `Fin (Nat.card I) ≃o I` for a finite linear order `I`. -/
noncomputable def canonicalOrderIsoFin (I : Type w) [LinearOrder I] [Finite I] :
    Fin (Nat.card I) ≃o I :=
  let _ := Fintype.ofFinite I; Fintype.orderIsoFinOfCardEq I Fintype.card_eq_nat_card

/-- Canonical full and faithful embedding `FinFamOrdEq C ⥤ FinFamOrdIso.{w} C`. -/
@[expose, simps] def finFamOrdEqToFinFamOrdIso : FinFamOrdEq C ⥤ FinFamOrdIso.{w} C where
  obj X := ⟨⟨ULift.{w} (Fin X.obj.obj.len), LinearOrder.lift' ULift.down ULift.down_injective,
    inferInstance, fun i ↦ X.obj.obj.obj i.down⟩⟩
  map α := ⟨⟨fun i ↦ ⟨α.hom.hom.f i.down⟩, fun i ↦ α.hom.hom.φ i.down⟩,
    Equiv.ulift.symm.bijective.comp (α.hom.property.comp Equiv.ulift.bijective),
    fun _ _ h ↦ α.property h⟩

private lemma eqToHom_heq_id {C : Type*} [Category* C] {x y z : C} (hx : x = y) (hz : x = z) :
    eqToHom hx ≍ 𝟙 z := by subst hx; subst hz; rfl

/-- `FinFamOrdEq C` is equivalent to `FinFamOrdIso.{w} C`. -/
noncomputable def finFamOrdEqEquivFinFamOrdIso : FinFamOrdEq C ≌ FinFamOrdIso.{w} C :=
  equivOfFullyFaithful (finFamOrdEqToFinFamOrdIso.{w} C)
    { preimage α :=
        ⟨⟨⟨fun i ↦ (α.hom.f ⟨i⟩).down, fun i ↦ α.hom.φ ⟨i⟩⟩,
            Equiv.ulift.bijective.comp (α.property.1.comp Equiv.ulift.symm.bijective)⟩,
          fun _ _ hab ↦ α.property.2 hab⟩
      map_preimage α := InducedWideCategory.Hom.ext (FinFamOrdFun.hom_ext (funext fun ⟨i⟩ ↦ rfl)
        fun ⟨i⟩ ↦ by simp [finFamOrdEqToFinFamOrdIso])
      preimage_map α := InducedWideCategory.Hom.ext (InducedWideCategory.Hom.ext
        (FinFamFunEq.hom_ext rfl (fun _ ↦ by simp [finFamOrdEqToFinFamOrdIso]))) }
    (fun Y ↦
      let e := canonicalOrderIsoFin Y.obj.I
      ⟨⟨⟨⟨Nat.card Y.obj.I, fun i ↦ Y.obj.obj (e i)⟩⟩⟩,
        WideSubcategory.isoMk
          { hom := ⟨fun i ↦ e i.down, fun _ ↦ 𝟙 _⟩
            inv := ⟨fun j ↦ ⟨e.symm j⟩, fun j ↦ eqToHom (by simp)⟩
            hom_inv_id := FinFamOrdFun.hom_hext
              (funext fun ⟨i⟩ ↦ by dsimp [finFamOrdEqToFinFamOrdIso]; simp)
              (fun ⟨i⟩ ↦ by
                dsimp [finFamOrdEqToFinFamOrdIso, FinFamOrdFun.comp_φ, FinFamOrdFun.id_φ]
                rw [Category.id_comp]
                exact eqToHom_heq_id (C := C) _ rfl)
            inv_hom_id := FinFamOrdFun.hom_hext
              (funext fun j ↦ by dsimp [finFamOrdEqToFinFamOrdIso]; simp)
              (fun j ↦ by
                dsimp [finFamOrdEqToFinFamOrdIso, FinFamOrdFun.comp_φ, FinFamOrdFun.id_φ]
                rw [Category.comp_id]
                exact eqToHom_heq_id (C := C) _ rfl) }
          ⟨e.toEquiv.bijective.comp Equiv.ulift.bijective, fun _ _ h ↦ e.monotone h⟩
          ⟨Equiv.ulift.symm.bijective.comp e.symm.toEquiv.bijective,
            fun _ _ h ↦ e.symm.monotone h⟩⟩)

/-- Forgetful functor `FinFamOrdFun.{w} C ⥤ FinFam.{w} C`. -/
@[expose, simps] def finFamOrdFunForget : FinFamOrdFun.{w} C ⥤ FinFam.{w} C where
  obj X := FinFam.mk X.I X.obj; map α := ObjectProperty.homMk ⟨α.f, α.φ⟩

/-- Canonical functor `FinFamOrdFun.{w} C ⥤ FinFamFunEq C` indexing each finite linear order by
`Fin (Nat.card I)`. -/
@[expose, simps] noncomputable def finFamOrdFunToFinFamFunEq :
    FinFamOrdFun.{w} C ⥤ FinFamFunEq C where
  obj X := ⟨Nat.card X.I, X.obj ∘ canonicalOrderIsoFin X.I⟩
  map {X Y} α :=
    ⟨(canonicalOrderIsoFin Y.I).symm ∘ α.f ∘ canonicalOrderIsoFin X.I,
      fun i ↦ α.φ (canonicalOrderIsoFin X.I i) ≫ eqToHom (congrArg Y.obj
        ((canonicalOrderIsoFin Y.I).apply_symm_apply (α.f (canonicalOrderIsoFin X.I i))).symm)⟩
  map_id X := FinFamFunEq.hom_ext (funext fun i ↦ by simp) (fun i ↦ by simp)
  map_comp {X Y Z} α β := FinFamFunEq.hom_hext (funext fun i ↦ by simp) (fun i ↦ by
    dsimp; simp only [comp_eqToHom_heq_iff]
    refine heq_comp rfl (by simp) (by simp) (comp_eqToHom_heq _ _).symm ?_
    have hc : ∀ a b : Y.I, a = b → (β.φ a : Y.obj a ⟶ _) ≍ β.φ b := by rintro a _ rfl; rfl
    exact (hc _ _ (by simp)).trans (comp_eqToHom_heq _ _).symm)

/-- `FinFamOrdFun.{w} C` is equivalent to `FinFamFunEq C`. -/
@[expose] noncomputable def finFamOrdFunEquivFinFamFunEq :
    FinFamOrdFun.{w} C ≌ FinFamFunEq C :=
  equivOfFullyFaithful (finFamOrdFunToFinFamFunEq.{w} C)
    { preimage {X Y} γ :=
        ⟨canonicalOrderIsoFin Y.I ∘ γ.f ∘ (canonicalOrderIsoFin X.I).symm,
          fun j ↦ eqToHom (congrArg X.obj ((canonicalOrderIsoFin X.I).apply_symm_apply j).symm) ≫
            γ.φ ((canonicalOrderIsoFin X.I).symm j)⟩
      map_preimage {X Y} γ := by
        dsimp only [finFamOrdFunToFinFamFunEq]
        refine FinFamFunEq.hom_hext (funext fun i ↦ by dsimp; simp) (fun i ↦ by
          dsimp
          simp only [comp_eqToHom_heq_iff, eqToHom_comp_heq_iff]
          have hc : ∀ a b : Fin (Nat.card X.I), a = b →
              (γ.φ a : X.obj ((canonicalOrderIsoFin X.I) a) ⟶ _) ≍ γ.φ b := by
            rintro a _ rfl; rfl
          exact hc _ _ (by simp))
      preimage_map {X Y} α := FinFamOrdFun.hom_hext
        (funext fun j ↦ by dsimp [finFamOrdFunToFinFamFunEq]; simp)
        (fun j ↦ by
          dsimp [finFamOrdFunToFinFamFunEq]
          simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
          have hc : ∀ a b : X.I, a = b →
              (α.φ a : X.obj a ⟶ _) ≍ α.φ b := by rintro a _ rfl; rfl
          exact hc _ _ (by simp)) }
    (fun Y ↦
      let X : FinFamOrdFun.{w} C :=
        ⟨ULift.{w} (Fin Y.len), LinearOrder.lift' ULift.down ULift.down_injective,
          inferInstance, fun i ↦ Y.obj i.down⟩
      let e := @canonicalOrderIsoFin X.I
        (instLinearOrderFinFamOrdFun X) (instFiniteFinFamOrdFun X)
      have hej : ∀ j : Fin Y.len, (e (e.symm ⟨j⟩)).down = j :=
        fun j ↦ congrArg ULift.down (e.apply_symm_apply ⟨j⟩)
      ⟨X,
        { hom := ⟨fun i ↦ (e i).down, fun _ ↦ 𝟙 _⟩
          inv := ⟨fun j ↦ e.symm ⟨j⟩, fun j ↦ eqToHom (congrArg Y.obj (hej j).symm)⟩
          hom_inv_id := by
            dsimp only [finFamOrdFunToFinFamFunEq]
            refine FinFamFunEq.hom_hext
              (funext fun i ↦ by dsimp; exact e.symm_apply_apply i)
              (fun i ↦ ?_)
            · rw [FinFamFunEq.comp_φ, FinFamFunEq.id_φ]
              dsimp only [FinFamOrdFun.obj, e, X]
              erw [Category.id_comp]
              exact eqToHom_heq_id (C := C) _ rfl
          inv_hom_id := by
            dsimp only [finFamOrdFunToFinFamFunEq]
            refine FinFamFunEq.hom_hext
              (funext fun j ↦ by dsimp; exact hej j)
              (fun j ↦ ?_)
            · rw [FinFamFunEq.comp_φ, FinFamFunEq.id_φ]
              dsimp only [FinFamOrdFun.obj, e, X]
              erw [Category.comp_id]
              exact eqToHom_heq_id (C := C) _ rfl }⟩)

end FinFamVariants

end Papers.arxiv_2504_19389
